import Target

private theorem OddWindow.sum_of_differences (g f : ℕ → ℤ) (e : ℕ)
    (step : ∀ n, f (n + 1) - f n = g (n + 1) ^ e) (t k : ℕ) :
    (∑ i ∈ Finset.Icc 1 k, g (t + i) ^ e) = f (t + k) - f t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, ← Nat.add_assoc, ← step]
    ring

private theorem OddWindow.residue_period (g : ℕ → ℤ)
    (rec : ∀ n, g (n + 2) = g (n + 1) + g n) (m : ℕ) (hm : 0 < m) :
    ∃ p : ℕ, 0 < p ∧ Even p ∧
      ∀ n : ℕ, (g (n + p) : ZMod m) = (g n : ZMod m) := by
  let : NeZero m := ⟨hm.ne'⟩
  let advance : Equiv.Perm (ZMod m × ZMod m) :=
    { toFun := fun z => (z.2, z.2 + z.1)
      invFun := fun z => (z.2 - z.1, z.1)
      left_inv := fun z => by ext <;> simp
      right_inv := fun z => by ext <;> simp }
  let state (n : ℕ) : ZMod m × ZMod m := (g n, g (n + 1))
  have hstep (n : ℕ) : state (n + 1) = advance (state n) := by
    apply Prod.ext
    · rfl
    · change (g (n + 2) : ZMod m) = (g (n + 1) : ZMod m) + (g n : ZMod m)
      rw [rec, Int.cast_add]
  have hiter (n i : ℕ) : state (n + i) = (advance ^ i) (state n) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← Nat.add_assoc, hstep, ih, pow_succ', Equiv.Perm.mul_apply]
  let q := orderOf advance
  have hq : 0 < q := orderOf_pos advance
  have hperiod : Function.Periodic state q := by
    intro n
    rw [hiter, pow_orderOf_eq_one]
    rfl
  refine ⟨2 * q, by omega, ⟨q, by omega⟩, ?_⟩
  intro n
  simpa [state, nsmul_eq_mul] using congrArg Prod.fst (hperiod.nsmul 2 n)

private theorem OddWindow.period_of_endpoint (g f : ℕ → ℤ) (e m p : ℕ)
    (step : ∀ n, f (n + 1) - f n = g (n + 1) ^ e) (hp : 0 < p) (he : Even p)
    (hmod : ∀ n : ℕ, (f (n + p) : ZMod m) = (f n : ZMod m))
    (bound : ∀ d k : ℕ, Odd k →
      (∀ t : ℕ, (f (t + k) : ZMod d) = (f t : ZMod d)) → d ∣ m) :
    ∃ p : ℕ, 0 < p ∧ Even p ∧ ∀ k : ℕ, Odd k →
      Nat.setGcd (Set.range fun t : ℕ => (∑ i ∈ Finset.Icc 1 (k + p), g (t + i) ^ e).natAbs) =
      Nat.setGcd (Set.range fun t : ℕ => (∑ i ∈ Finset.Icc 1 k, g (t + i) ^ e).natAbs) := by
  let C (k : ℕ) := Nat.setGcd (Set.range fun t : ℕ =>
    (∑ i ∈ Finset.Icc 1 k, g (t + i) ^ e).natAbs)
  have dvd_iff (k d : ℕ) : d ∣ C k ↔
      ∀ t : ℕ, (f (t + k) : ZMod d) = (f t : ZMod d) := by
    simp only [C, Nat.dvd_setGcd_iff, Set.forall_mem_range,
      OddWindow.sum_of_differences g f e step]
    apply forall_congr'
    intro t
    rw [← Int.natAbs_natCast d, Int.natAbs_dvd_natAbs,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  have hbound (k : ℕ) (hk : Odd k) : C k ∣ m :=
    bound (C k) k hk ((dvd_iff k (C k)).mp dvd_rfl)
  refine ⟨p, hp, he, fun k hk => ?_⟩
  change C (k + p) = C k
  have hcast (d : ℕ) (hd : d ∣ m) (n : ℕ) :
      (f (n + p) : ZMod d) = (f n : ZMod d) := by
    simpa only [ZMod.castHom_apply, ZMod.cast_intCast hd] using
      congrArg (ZMod.castHom hd (ZMod d)) (hmod n)
  have hiff (d : ℕ) (hd : d ∣ m) : d ∣ C (k + p) ↔ d ∣ C k := by
    simp only [dvd_iff, ← Nat.add_assoc, hcast d hd]
  exact Nat.dvd_antisymm
    ((hiff (C (k + p)) (hbound (k + p) (hk.add_even he))).mp dvd_rfl)
    ((hiff (C k) (hbound k hk)).mpr dvd_rfl)

private def OddWindow.characteristic (g : ℕ → ℤ) (n : ℕ) : ℤ :=
  g (n + 1) ^ 2 - g n * g (n + 1) - g n ^ 2

private theorem OddWindow.characteristic_step (g : ℕ → ℤ)
    (rec : ∀ n, g (n + 2) = g (n + 1) + g n) (n : ℕ) :
    OddWindow.characteristic g (n + 1) = -OddWindow.characteristic g n := by
  unfold OddWindow.characteristic
  rw [rec n]
  ring

private theorem OddWindow.characteristic_add (g : ℕ → ℤ)
    (rec : ∀ n, g (n + 2) = g (n + 1) + g n) (n k : ℕ) :
    OddWindow.characteristic g (n + k) = (-1 : ℤ) ^ k * OddWindow.characteristic g n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, OddWindow.characteristic_step g rec, ih, pow_succ]
    ring

private theorem OddWindow.characteristic_nonzero {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) :
    b ^ 2 - a * b - a ^ 2 ≠ 0 := by
  intro hz
  by_cases ha : a = 0
  · rw [ha] at hz
    have hb : b = 0 := by nlinarith
    exact h.elim (fun hn => hn ha) (fun hn => hn hb)
  · have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha
    have hdisc : (2 * b - a) ^ 2 = 5 * a ^ 2 := by nlinarith
    have hdiscQ : (2 * (b : ℚ) - (a : ℚ)) ^ 2 = 5 * (a : ℚ) ^ 2 := by
      exact_mod_cast hdisc
    have hs : IsSquare (5 : ℚ) := (isSquare_iff_exists_sq _).mpr
      ⟨(2 * (b : ℚ) - a) / a, by
        rw [div_pow, hdiscQ, mul_div_cancel_right₀ _ (pow_ne_zero _ haQ)]⟩
    have hnot : ¬ IsSquare (5 : ℕ) := (Nat.prime_iff.mp (by norm_num : Nat.Prime 5)).not_isSquare
    exact hnot (Rat.isSquare_natCast_iff.mp hs)

private theorem OddWindow.linear_bound (g : ℕ → ℤ)
    (rec : ∀ n, g (n + 2) = g (n + 1) + g n) (d k : ℕ) (hk : Odd k)
    (shift : ∀ t : ℕ, (g (t + k + 2) : ZMod d) = (g (t + 2) : ZMod d)) :
    d ∣ (2 * OddWindow.characteristic g 0).natAbs := by
  let q := OddWindow.characteristic g
  have hq : (q (2 + k) : ZMod d) = (q 2 : ZMod d) := by
    unfold q OddWindow.characteristic
    push_cast
    have h0 := shift 0
    have h1 := shift 1
    simp only [Nat.zero_add] at h0
    rw [show 2 + k = k + 2 by omega,
      show k + 2 + 1 = 1 + k + 2 by omega, h0, h1]
  have hs : q (2 + k) = -q 2 := by
    dsimp only [q]
    rw [OddWindow.characteristic_add g rec, hk.neg_one_pow]
    ring
  rw [← Int.natAbs_natCast d, Int.natAbs_dvd_natAbs,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h2 : q 2 = q 0 := by
    simpa [q] using OddWindow.characteristic_add g rec 0 2
  rw [hs, h2] at hq
  push_cast at hq ⊢
  linear_combination -hq

private theorem OddWindow.product_characteristic (g : ℕ → ℤ)
    (rec : ∀ n, g (n + 2) = g (n + 1) + g n) (n : ℕ) :
    OddWindow.characteristic g n =
      -(g (n + 2) * g (n + 3)) + 3 * (g (n + 1) * g (n + 2)) - g n * g (n + 1) := by
  unfold OddWindow.characteristic
  rw [show n + 3 = (n + 1) + 2 by omega, rec (n + 1), rec n]
  ring

private theorem OddWindow.square_bound (g : ℕ → ℤ)
    (rec : ∀ n, g (n + 2) = g (n + 1) + g n) (d k : ℕ) (hk : Odd k)
    (shift : ∀ t : ℕ,
      (↑(g (t + k) * g (t + k + 1)) : ZMod d) = ↑(g t * g (t + 1))) :
    d ∣ (2 * OddWindow.characteristic g 0).natAbs := by
  let q := OddWindow.characteristic g
  have hq : (q k : ZMod d) = (q 0 : ZMod d) := by
    dsimp only [q]
    rw [OddWindow.product_characteristic g rec, OddWindow.product_characteristic g rec]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_ofNat]
    have h0 := shift 0
    have h1 := shift 1
    have h2 := shift 2
    simp only [Nat.zero_add, Int.cast_mul] at h0 h1 h2
    rw [show k + 2 = 2 + k by omega,
      show k + 3 = 2 + k + 1 by omega, h2,
      show k + 1 = 1 + k by omega, show 2 + k = 1 + k + 1 by omega, h1]
    simpa only [Nat.add_comm 1 k] using congrArg (fun x : ZMod d =>
      -((g 2 : ZMod d) * (g 3 : ZMod d)) + 3 * ((g 1 : ZMod d) * (g 2 : ZMod d)) - x) h0
  have hs : q k = -q 0 := by
    dsimp only [q]
    simpa [hk.neg_one_pow] using OddWindow.characteristic_add g rec 0 k
  rw [hs] at hq
  rw [← Int.natAbs_natCast d, Int.natAbs_dvd_natAbs,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hq ⊢
  linear_combination -hq

theorem wishpool_solution : wishpool_target_prop := by
  intro a b
  let g : ℕ → ℤ := (Real.fibRec : LinearRecurrence ℤ).mkSol ![a, b]
  let C (e k : ℕ) := Nat.setGcd (Set.range fun t : ℕ =>
    (∑ i ∈ Finset.Icc 1 k, g (t + i) ^ e).natAbs)
  let P (e : ℕ) := ∃ p : ℕ, 0 < p ∧ Even p ∧
    ∀ k : ℕ, Odd k → C e (k + p) = C e k
  change (P 1 ↔ True) ∧ (P 2 ↔ True)
  have hzero : g 0 = a := by
    exact (Real.fibRec : LinearRecurrence ℤ).mkSol_eq_init ![a, b] ⟨0, by decide⟩
  have hone : g 1 = b := by
    exact (Real.fibRec : LinearRecurrence ℤ).mkSol_eq_init ![a, b] ⟨1, by decide⟩
  have hrec (n : ℕ) : g (n + 2) = g (n + 1) + g n := by
    have h := (Real.fibRec : LinearRecurrence ℤ).is_sol_mkSol ![a, b] n
    change g (n + 2) = ∑ i : Fin 2, (![1, 1] : Fin 2 → ℤ) i * g (n + i.val) at h
    simpa [Fin.sum_univ_two, add_comm] using h
  by_cases h : a = 0 ∧ b = 0
  · have hg (n : ℕ) : g n = 0 := by
      induction n using Nat.twoStepInduction with
      | zero => exact hzero.trans h.1
      | one => exact hone.trans h.2
      | more n h0 h1 => rw [hrec n, h0, h1, zero_add]
    have hperiod (e : ℕ) (he : e ≠ 0) : P e := by
      refine ⟨2, by decide, ⟨1, by decide⟩, fun k _ => ?_⟩
      simp [C, hg, zero_pow he]
    exact ⟨iff_true_intro (hperiod 1 (by decide)), iff_true_intro (hperiod 2 (by decide))⟩
  let m := (2 * OddWindow.characteristic g 0).natAbs
  have hm : 0 < m := by
    apply Int.natAbs_pos.mpr
    apply mul_ne_zero (by decide)
    change g 1 ^ 2 - g 0 * g 1 - g 0 ^ 2 ≠ 0
    rw [hzero, hone]
    apply OddWindow.characteristic_nonzero
    by_cases ha : a = 0
    · exact Or.inr (fun hb => h ⟨ha, hb⟩)
    · exact Or.inl ha
  obtain ⟨p, hp, he, period⟩ := OddWindow.residue_period g hrec m hm
  constructor
  · apply iff_true_intro
    apply OddWindow.period_of_endpoint g (fun n => g (n + 2)) 1 m p
    · intro n
      rw [hrec (n + 1)]
      ring
    · exact hp
    · exact he
    · intro n
      rw [show n + p + 2 = n + 2 + p by omega, period]
    · exact OddWindow.linear_bound g hrec
  · apply iff_true_intro
    apply OddWindow.period_of_endpoint g (fun n => g n * g (n + 1)) 2 m p
    · intro n
      rw [hrec n]
      ring
    · exact hp
    · exact he
    · intro n
      push_cast
      rw [show n + p + 1 = n + 1 + p by omega, period, period]
    · exact OddWindow.square_bound g hrec
