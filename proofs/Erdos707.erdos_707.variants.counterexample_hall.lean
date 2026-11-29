import FormalConjectures.ErdosProblems.«707»
import Mathlib.Tactic

/-! Shorter proof that `{1, 3, 9, 10, 13}` embeds in no finite perfect difference set via Baer's polarity argument. -/

namespace Erdos707HallShort

private lemma even_card_of_fpf_inv {α : Type*} [DecidableEq α] (T : Finset α) (f : α → α)
    (hm : ∀ x ∈ T, f x ∈ T) (hi : ∀ x ∈ T, f (f x) = x) (hn : ∀ x ∈ T, f x ≠ x) :
    Even T.card := by
  induction hn_eq : T.card using Nat.strong_induction_on generalizing T with
  | h n ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp [← hn_eq]
    · let T' := (T.erase (f x)).erase x
      have hx' : x ∈ T.erase (f x) := Finset.mem_erase.2 ⟨(hn x hx).symm, hx⟩
      have hcard : T'.card + 2 = T.card := by
        have h1 := Finset.card_erase_add_one hx'
        have h2 := Finset.card_erase_add_one (hm x hx)
        dsimp [T']; omega
      have hev : Even T'.card := ih T'.card (by omega) T'
        (fun z hz => by
          rcases Finset.mem_erase.1 hz with ⟨hzx, hz'⟩
          rcases Finset.mem_erase.1 hz' with ⟨hzfx, hzT⟩
          refine Finset.mem_erase.2 ⟨fun e => hzfx (by rw [← hi z hzT, e]),
            Finset.mem_erase.2 ⟨fun e => hzx (by rw [← hi z hzT, e, hi x hx]), hm z hzT⟩⟩)
        (fun z hz => hi z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)))
        (fun z hz => hn z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))) rfl
      rw [← hn_eq, ← hcard]; exact hev.add (by decide)

private lemma natCast_ne_zero {v k : ℕ} (hk0 : 0 < k) (hkv : k < v) : (k : ZMod v) ≠ 0 := fun h0 =>
  absurd (Nat.le_of_dvd hk0 ((ZMod.natCast_eq_zero_iff k v).1 h0)) (by omega)

end Erdos707HallShort

theorem OMA.solution : type_of% @Erdos707.erdos_707.variants.counterexample_hall := by
  open Erdos707HallShort in
  rintro A rfl
  refine ⟨(by simp : ({1, 3, 9, 10, 13} : Set ℕ).Finite).to_subtype, ?_, ?_⟩
  · have hdec : ∀ a ∈ ({1, 3, 9, 10, 13} : Finset ℕ), ∀ b ∈ ({1, 3, 9, 10, 13} : Finset ℕ),
        ∀ c ∈ ({1, 3, 9, 10, 13} : Finset ℕ), ∀ d ∈ ({1, 3, 9, 10, 13} : Finset ℕ),
        a + c = b + d → (a = b ∧ c = d) ∨ (a = d ∧ c = b) := by decide
    exact fun a ha b hb c hc d hd h =>
      hdec a (by simpa using ha) b (by simpa using hb) c (by simpa using hc) d (by simpa using hd) h
  · intro B v hv hAB hPDS
    classical
    have : NeZero v := ⟨by omega⟩
    have hinj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, (b₁ : ZMod v) = b₂ → b₁ = b₂ := fun b₁ hb₁ b₂ hb₂ heq => by
      by_contra hne
      exact hPDS.mapsTo (x := (b₁, b₂)) (Set.mem_offDiag.2 ⟨hb₁, hb₂, hne⟩) (sub_eq_zero.2 heq)
    let S : Finset (ZMod v) := Finset.univ.filter fun x => ∃ b ∈ B, (b : ZMod v) - 9 = x
    have hmem : ∀ b ∈ B, (b : ZMod v) - 9 ∈ S := fun b hb =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hb, rfl⟩
    have huniq : ∀ d : ZMod v, d ≠ 0 → ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a - b = d ∧
        ∀ a' ∈ S, ∀ b' ∈ S, a' ≠ b' → a' - b' = d → a' = a ∧ b' = b := by
      intro d hd
      obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, hdiff⟩ := hPDS.surjOn hd
      refine ⟨(a : ZMod v) - 9, hmem a ha, (b : ZMod v) - 9, hmem b hb,
        fun h => hab (hinj a ha b hb (by linear_combination h)), by linear_combination hdiff, ?_⟩
      intro x hx y hy hxy hxyd
      obtain ⟨a', ha', rfl⟩ := (Finset.mem_filter.1 hx).2
      obtain ⟨b', hb', rfl⟩ := (Finset.mem_filter.1 hy).2
      have hdiff' : (a' : ZMod v) - b' = d := by linear_combination hxyd
      have heq := hPDS.injOn (x₁ := (a', b')) (x₂ := (a, b))
        (Set.mem_offDiag.2 ⟨ha', hb', fun h : a' = b' => hxy (by rw [h])⟩)
        (Set.mem_offDiag.2 ⟨ha, hb, hab⟩) (hdiff'.trans hdiff.symm)
      have hae : a' = a := congrArg Prod.fst heq
      have hbe : b' = b := congrArg Prod.snd heq
      exact ⟨by rw [hae], by rw [hbe]⟩
    have hcard_eq : S.card * (S.card - 1) = v - 1 := by
      have hbij : S.offDiag.card = (Finset.univ.erase (0 : ZMod v)).card :=
        Finset.card_bij (fun p _ => p.1 - p.2)
          (fun p hp => Finset.mem_erase.2 ⟨sub_ne_zero.2 (Finset.mem_offDiag.1 hp).2.2, Finset.mem_univ _⟩)
          (fun p₁ hp₁ p₂ hp₂ heq => by
            rcases Finset.mem_offDiag.1 hp₁ with ⟨h1a, h1b, h1ne⟩
            rcases Finset.mem_offDiag.1 hp₂ with ⟨h2a, h2b, h2ne⟩
            obtain ⟨_, _, _, _, _, _, hu⟩ := huniq (p₁.1 - p₁.2) (sub_ne_zero.2 h1ne)
            have e1 := hu p₁.1 h1a p₁.2 h1b h1ne rfl
            have e2 := hu p₂.1 h2a p₂.2 h2b h2ne heq.symm
            exact Prod.ext (e1.1.trans e2.1.symm) (e1.2.trans e2.2.symm))
          (fun d hd => by
            obtain ⟨a, ha, b, hb, hab, hdiff, _⟩ := huniq d (Finset.mem_erase.1 hd).1
            exact ⟨(a, b), Finset.mem_offDiag.2 ⟨ha, hb, hab⟩, hdiff⟩)
      have hoff : S.card * (S.card - 1) = S.offDiag.card := by
        rw [Finset.offDiag_card]; rcases S.card with _ | k <;> simp [Nat.succ_mul, Nat.mul_succ]
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at hbij
      omega
    have hcard5 : 5 ≤ S.card := by
      let Af : Finset ℕ := {1, 3, 9, 10, 13}
      have hAf : ∀ x ∈ Af, x ∈ B := fun x hx => hAB (by simpa [Af] using hx)
      have hsub : Af.image (fun x : ℕ => (x : ZMod v) - 9) ⊆ S := fun z hz => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz; exact hmem x (hAf x hx)
      have hc : (Af.image (fun x : ℕ => (x : ZMod v) - 9)).card = 5 := by
        rw [Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ e =>
          hinj x₁ (hAf x₁ hx₁) x₂ (hAf x₂ hx₂) (by linear_combination e)]
        decide
      exact le_trans hc.ge (Finset.card_le_card hsub)
    set q := S.card - 1
    have hq_card : S.card = q + 1 := by omega
    have hv_eq : v = q ^ 2 + q + 1 := by
      have : (q + 1) * q = v - 1 := hq_card ▸ hcard_eq
      have : (q + 1) * q + 1 = v := by omega
      nlinarith
    have hv_ge : 21 ≤ v := by nlinarith
    have hv_odd : Odd v := by rcases Nat.even_mul_succ_self q with ⟨m, hm⟩; exact ⟨m, by nlinarith⟩
    obtain ⟨u, hu⟩ : IsUnit (2 : ZMod v) := by
      simpa using (ZMod.isUnit_iff_coprime 2 v).2 (Nat.coprime_two_left.2 hv_odd)
    let L (y : ZMod v) : Finset (ZMod v) := S.image (· + y)
    have memL {y x : ZMod v} : x ∈ L y ↔ x - y ∈ S :=
      ⟨fun h => by obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h; simpa using hs,
       fun h => Finset.mem_image.2 ⟨x - y, h, sub_add_cancel x y⟩⟩
    have cardL (y : ZMod v) : (L y).card = q + 1 := by
      rw [Finset.card_image_of_injective _ (add_left_injective y), hq_card]
    let Abs : Finset (ZMod v) := S.image fun s => (↑(u⁻¹) : ZMod v) * s
    have memAbs {x : ZMod v} : x ∈ Abs ↔ (2 : ZMod v) * x ∈ S := by
      constructor
      · intro h; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h
        rwa [← hu, ← mul_assoc, Units.mul_inv, one_mul]
      · intro h; refine Finset.mem_image.2 ⟨2 * x, h, ?_⟩
        rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
    have cardAbs : Abs.card = q + 1 := by
      rw [Finset.card_image_of_injective _ fun a b e => by
        simpa [← mul_assoc] using congrArg ((u : ZMod v) * ·) e, hq_card]
    have hline_uniq : ∀ {x₁ x₂ : ZMod v}, x₁ ≠ x₂ →
        ∃ y, x₁ ∈ L y ∧ x₂ ∈ L y ∧ ∀ y', x₁ ∈ L y' → x₂ ∈ L y' → y' = y := by
      intro x₁ x₂ hx
      obtain ⟨a, ha, b, hb, _, hd, hu'⟩ := huniq (x₁ - x₂) (sub_ne_zero.2 hx)
      refine ⟨x₁ - a, memL.2 (by convert ha using 1; ring), memL.2 (by convert hb using 1; linear_combination hd),
        fun y' h1 h2 => ?_⟩
      obtain ⟨e, _⟩ := hu' (x₁ - y') (memL.1 h1) (x₂ - y') (memL.1 h2)
        (fun h => hx (by linear_combination h)) (by ring)
      linear_combination -e
    have habs_inter : ∀ {y : ZMod v}, -(2 : ZMod v) * y ∈ S → L y ∩ Abs = {-y} := by
      intro y hy; ext p; simp only [Finset.mem_inter, memL, memAbs, Finset.mem_singleton]
      refine ⟨fun ⟨hpy, h2p⟩ => ?_, fun h => by subst h; exact ⟨by convert hy using 1; ring, by convert hy using 1; ring⟩⟩
      by_contra hne
      have hsn : p + y ≠ 0 := fun h => hne (by linear_combination h)
      obtain ⟨_, _, _, _, _, _, hu'⟩ := huniq (p + y) hsn
      have e1 := hu' (p - y) hpy (-(2 : ZMod v) * y) hy (fun h => hsn (by linear_combination h)) (by ring)
      have e2 := hu' (2 * p) h2p (p - y) hpy (fun h => hsn (by linear_combination h)) (by ring)
      exact hne (by linear_combination -(e1.1.trans e2.1.symm))
    have hnon_abs_even : ∀ {y : ZMod v}, -(2 : ZMod v) * y ∉ S → Even (L y \ Abs).card := by
      intro y hy
      have hne0 : ∀ p ∈ L y, p + y ≠ 0 := fun p hp h0 =>
        hy (by convert memL.1 hp using 1; linear_combination -h0)
      have hpart : ∀ p, p + y ≠ 0 → ∃ p' ∈ L y, p' + p ∈ S ∧ ∀ r ∈ L y, r + p ∈ S → r = p' := by
        intro p hp
        obtain ⟨a, ha, b, hb, _, hd, hu'⟩ := huniq (p + y) hp
        refine ⟨b + y, memL.2 (by convert hb using 1; ring), by convert ha using 1; linear_combination -hd,
          fun r hr1 hr2 => ?_⟩
        have e := (hu' (r + p) hr2 (r - y) (memL.1 hr1) (fun h => hp (by linear_combination h)) (by ring)).2
        linear_combination e
      let f : ZMod v → ZMod v := fun p => if h : p + y ≠ 0 then Classical.choose (hpart p h) else p
      have hf : ∀ p ∈ L y, f p ∈ L y ∧ f p + p ∈ S ∧ ∀ r ∈ L y, r + p ∈ S → r = f p := fun p hp => by
        simp only [f, dif_pos (hne0 p hp)]; exact Classical.choose_spec (hpart p (hne0 p hp))
      have hinv : ∀ p ∈ L y, f (f p) = p := fun p hp => by
        obtain ⟨hfp, hsum, _⟩ := hf p hp
        exact ((hf (f p) hfp).2.2 p hp (by convert hsum using 1; ring)).symm
      have hfix : ∀ p ∈ L y, f p = p ↔ p ∈ Abs := fun p hp =>
        ⟨fun e => memAbs.2 (by convert (hf p hp).2.1 using 1; rw [e]; ring),
         fun h => ((hf p hp).2.2 p hp (by convert memAbs.1 h using 1; ring)).symm⟩
      refine even_card_of_fpf_inv (L y \ Abs) f
        (fun p hp => by
          rcases Finset.mem_sdiff.1 hp with ⟨hpL, hpA⟩
          have hfpL := (hf p hpL).1
          refine Finset.mem_sdiff.2 ⟨hfpL, fun hfpA => hpA ?_⟩
          have e := (hfix (f p) hfpL).2 hfpA
          rw [hinv p hpL] at e; exact e ▸ hfpA)
        (fun p hp => hinv p (Finset.mem_sdiff.1 hp).1)
        (fun p hp e => (Finset.mem_sdiff.1 hp).2 ((hfix p (Finset.mem_sdiff.1 hp).1).1 e))
    have hS_elt (k : ℕ) (hk : k ∈ ({1, 3, 9, 10, 13} : Set ℕ)) : (k : ZMod v) - 9 ∈ S := hmem k (hAB hk)
    have hm8 : -(8 : ZMod v) ∈ S := by convert hS_elt 1 (by simp) using 1; norm_num
    have hm6 : -(6 : ZMod v) ∈ S := by convert hS_elt 3 (by simp) using 1; norm_num
    have h0S : (0 : ZMod v) ∈ S := by convert hS_elt 9 (by simp) using 1; norm_num
    have h1S : (1 : ZMod v) ∈ S := by convert hS_elt 10 (by simp) using 1; norm_num
    have h4S : (4 : ZMod v) ∈ S := by convert hS_elt 13 (by simp) using 1; norm_num
    have ham4 : -(4 : ZMod v) ∈ Abs := memAbs.2 (by convert hm8 using 1; ring)
    have ham3 : -(3 : ZMod v) ∈ Abs := memAbs.2 (by convert hm6 using 1; ring)
    have ha0 : (0 : ZMod v) ∈ Abs := memAbs.2 (by convert h0S using 1; ring)
    have ha2 : (2 : ZMod v) ∈ Abs := memAbs.2 (by convert h4S using 1; ring)
    have hlm4 : -(4 : ZMod v) ∈ L (-4) := memL.2 (by convert h0S using 1; ring)
    have hlm3 : -(3 : ZMod v) ∈ L (-4) := memL.2 (by convert h1S using 1; ring)
    have hl0 : (0 : ZMod v) ∈ L (-4) := memL.2 (by convert h4S using 1; ring)
    have hne1 : (1 : ZMod v) ≠ 0 := by simpa using natCast_ne_zero (v := v) (k := 1) (by omega) (by omega)
    have hne3 : (3 : ZMod v) ≠ 0 := by simpa using natCast_ne_zero (v := v) (k := 3) (by omega) (by omega)
    have hne4 : (4 : ZMod v) ≠ 0 := by simpa using natCast_ne_zero (v := v) (k := 4) (by omega) (by omega)
    have hne6 : (6 : ZMod v) ≠ 0 := by simpa using natCast_ne_zero (v := v) (k := 6) (by omega) (by omega)
    have hcard3 : 3 ≤ (L (-4) ∩ Abs).card := by
      have hsub : ({-(4 : ZMod v), -3, 0} : Finset (ZMod v)) ⊆ L (-4) ∩ Abs := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_inter.2 ⟨hlm4, ham4⟩
        · exact Finset.mem_inter.2 ⟨hlm3, ham3⟩
        · exact Finset.mem_inter.2 ⟨hl0, ha0⟩
      have h1 : -(4 : ZMod v) ≠ -3 := fun h => hne1 (by linear_combination -h)
      have h2 : -(4 : ZMod v) ≠ 0 := fun h => hne4 (by linear_combination -h)
      have h3 : -(3 : ZMod v) ≠ 0 := fun h => hne3 (by linear_combination -h)
      have hc : ({-(4 : ZMod v), -3, 0} : Finset (ZMod v)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
          Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
      exact le_trans hc.ge (Finset.card_le_card hsub)
    rcases Nat.even_or_odd q with ⟨kq, hq_even⟩ | ⟨kq, hq_odd⟩
    · have hline_pos : ∀ y : ZMod v, 1 ≤ (L y ∩ Abs).card := fun y => by
        by_cases hy : -(2 : ZMod v) * y ∈ S
        · rw [habs_inter hy]; simp
        · have htot := Finset.card_inter_add_card_sdiff (L y) Abs
          rw [cardL] at htot
          rcases hnon_abs_even hy with ⟨m, hm⟩; omega
      have hsub : L (-4) ⊆ Abs := fun p hpL => by
        by_contra hpA
        let Y : Finset (ZMod v) := Finset.univ.filter fun y => p ∈ L y
        have hYcard : Y.card = q + 1 := by
          have : Y.card = S.card := Finset.card_bij (fun y _ => p - y)
            (fun y hy => memL.1 (Finset.mem_filter.1 hy).2)
            (fun _ _ _ _ e => by linear_combination -e)
            (fun s hs => ⟨p - s, Finset.mem_filter.2 ⟨Finset.mem_univ _, memL.2 (by convert hs using 1; ring)⟩, by ring⟩)
          rw [this, hq_card]
        have hbiU : Y.biUnion (fun y => L y ∩ Abs) = Abs := by
          ext a; simp only [Finset.mem_biUnion, Finset.mem_inter, Y, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨_, _, _, ha⟩ => ha, fun ha => ?_⟩
          obtain ⟨y, hpy, hay, _⟩ := hline_uniq fun e : p = a => hpA (e ▸ ha)
          exact ⟨y, hpy, hay, ha⟩
        have hdisj : (Y : Set (ZMod v)).PairwiseDisjoint fun y => L y ∩ Abs := fun y₁ hy₁ y₂ hy₂ hne => by
          rw [Function.onFun, Finset.disjoint_left]; intro a ha1 ha2
          obtain ⟨_, _, _, hu'⟩ := hline_uniq fun e : p = a => hpA (e ▸ (Finset.mem_inter.1 ha1).2)
          exact hne ((hu' y₁ (Finset.mem_filter.1 hy₁).2 (Finset.mem_inter.1 ha1).1).trans
            (hu' y₂ (Finset.mem_filter.1 hy₂).2 (Finset.mem_inter.1 ha2).1).symm)
        have hsum : ∑ y ∈ Y, (L y ∩ Abs).card = ∑ _ ∈ Y, 1 := by
          rw [← Finset.card_biUnion hdisj, hbiU, cardAbs, Finset.sum_const, smul_eq_mul, mul_one, hYcard]
        have hm4Y : -(4 : ZMod v) ∈ Y := Finset.mem_filter.2 ⟨Finset.mem_univ _, hpL⟩
        have h1 := ((Finset.sum_eq_sum_iff_of_le fun y _ => hline_pos y).1 hsum.symm (-4) hm4Y).symm
        omega
      have heqLA : L (-4) = Abs := Finset.eq_of_subset_of_card_le hsub (by rw [cardAbs, cardL])
      have h2L : (2 : ZMod v) ∈ L (-4) := by rwa [heqLA]
      have h6S : (6 : ZMod v) ∈ S := by convert memL.1 h2L using 1; ring
      obtain ⟨_, _, _, _, _, _, hu6⟩ := huniq 6 hne6
      have e1 := hu6 6 h6S 0 h0S hne6 (by ring)
      have e2 := hu6 0 h0S (-6) hm6 (fun h => hne6 (by linear_combination h)) (by ring)
      exact hne6 (e1.1.trans e2.1.symm)
    · let Y : Finset (ZMod v) := Finset.univ.filter fun y => (0 : ZMod v) ∈ L y ∧ y ≠ 0
      have hYcard : Y.card = q := by
        have hbij : Y.card = (S.erase (0 : ZMod v)).card := Finset.card_bij (fun y _ => -y)
          (fun y hy => by
            rcases (Finset.mem_filter.1 hy).2 with ⟨h0L, hyne⟩
            exact Finset.mem_erase.2 ⟨neg_ne_zero.2 hyne, by simpa [memL] using h0L⟩)
          (fun _ _ _ _ e => neg_inj.1 e)
          (fun s hs => by
            rcases Finset.mem_erase.1 hs with ⟨hsne, hsS⟩
            exact ⟨-s, Finset.mem_filter.2 ⟨Finset.mem_univ _, memL.2 (by simpa using hsS), neg_ne_zero.2 hsne⟩, neg_neg s⟩)
        rw [hbij, Finset.card_erase_of_mem h0S, hq_card]; omega
      have hge1 : ∀ y ∈ Y, 1 ≤ ((L y ∩ Abs).erase 0).card := fun y hy => by
        rcases (Finset.mem_filter.1 hy).2 with ⟨h0L, hyne⟩
        have h0in : (0 : ZMod v) ∈ L y ∩ Abs := Finset.mem_inter.2 ⟨h0L, ha0⟩
        have hnot_tan : -(2 : ZMod v) * y ∉ S := fun htan => by
          rw [habs_inter htan] at h0in
          exact hyne (by linear_combination Finset.mem_singleton.1 h0in)
        have htot := Finset.card_inter_add_card_sdiff (L y) Abs
        rw [cardL] at htot
        have hpos : 1 ≤ (L y ∩ Abs).card := Finset.card_pos.2 ⟨0, h0in⟩
        have her := Finset.card_erase_of_mem h0in
        rcases hnon_abs_even hnot_tan with ⟨m, hm⟩; omega
      have hbiU : Y.biUnion (fun y => (L y ∩ Abs).erase 0) = Abs.erase 0 := by
        ext a; simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_inter, Y, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨_, _, hane, _, haA⟩ => ⟨hane, haA⟩, fun ⟨hane, haA⟩ => ?_⟩
        obtain ⟨y, h0y, hay, _⟩ := hline_uniq (Ne.symm hane)
        have hyne : y ≠ 0 := fun h => by
          subst h
          have ha_in : a ∈ L 0 ∩ Abs := Finset.mem_inter.2 ⟨hay, haA⟩
          rw [habs_inter (by convert h0S using 1; ring)] at ha_in
          exact hane (by simpa using Finset.mem_singleton.1 ha_in)
        exact ⟨y, ⟨h0y, hyne⟩, hane, hay, haA⟩
      have hdisj : (Y : Set (ZMod v)).PairwiseDisjoint fun y => (L y ∩ Abs).erase 0 := fun y₁ hy₁ y₂ hy₂ hne => by
        rw [Function.onFun, Finset.disjoint_left]; intro a ha1' ha2'
        obtain ⟨_, _, _, hu'⟩ := hline_uniq (Ne.symm (Finset.mem_erase.1 ha1').1)
        exact hne ((hu' y₁ (Finset.mem_filter.1 hy₁).2.1 (Finset.mem_inter.1 (Finset.mem_erase.1 ha1').2).1).trans
          (hu' y₂ (Finset.mem_filter.1 hy₂).2.1 (Finset.mem_inter.1 (Finset.mem_erase.1 ha2').2).1).symm)
      have hsum : ∑ y ∈ Y, ((L y ∩ Abs).erase 0).card = ∑ _ ∈ Y, 1 := by
        rw [← Finset.card_biUnion hdisj, hbiU, Finset.card_erase_of_mem ha0, cardAbs,
          Finset.sum_const, smul_eq_mul, mul_one, hYcard]; omega
      have hm4Y : -(4 : ZMod v) ∈ Y := Finset.mem_filter.2 ⟨Finset.mem_univ _, hl0,
        fun e => hne4 (by linear_combination -e)⟩
      have h1 := ((Finset.sum_eq_sum_iff_of_le hge1).1 hsum.symm (-4) hm4Y).symm
      have her := Finset.card_erase_of_mem (Finset.mem_inter.2 ⟨hl0, ha0⟩)
      omega
