set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Nobili

def Q (A B C : Int) (x y : Int) : Int :=
  A * (x * x) + 2 * B * (x * y) + C * (y * y)

def Fplus (A B C p q r s : Int) : Int :=
  Q A B C p q + Q A B C r s + Q A B C (p + r) (q + s)

theorem sq_nonneg_int (x : Int) : 0 <= x * x := by
  by_cases h : 0 <= x
  · exact Int.mul_nonneg h h
  · have hx : x < 0 := by omega
    have hn : 0 <= -x := by omega
    have h2 : 0 <= (-x) * (-x) := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at h2
    exact h2

theorem sq_ne_zero {x : Int} (h : x ≠ 0) : x * x ≠ 0 := by
  intro hz
  exact h ((Int.mul_eq_zero.mp hz).elim (fun h1 => h1) (fun h1 => h1))

theorem one_le_sq {x : Int} (h : x ≠ 0) : 1 <= x * x := by
  have hnn : 0 <= x * x := sq_nonneg_int x
  have hnz : x * x ≠ 0 := sq_ne_zero h
  omega

theorem eisenstein_identity (p q r s : Int) :
    4 * (p * p + p * r + r * r) * (q * q + q * s + s * s)
      - (2 * p * q + 2 * r * s + p * s + q * r)
          * (2 * p * q + 2 * r * s + p * s + q * r)
    = 3 * (p * s - q * r) * (p * s - q * r) := by
  grind

theorem Fplus_expand (A B C p q r s : Int) :
    Fplus A B C p q r s
      = 2 * (A * (p * p + p * r + r * r)
           + B * (2 * p * q + 2 * r * s + p * s + q * r)
           + C * (q * q + q * s + s * s)) := by
  unfold Fplus Q
  grind

theorem eisenstein_norm_ge_one (p r : Int) (h : p ≠ 0 ∨ r ≠ 0) :
    1 <= p * p + p * r + r * r := by
  have h4 : 4 * (p * p + p * r + r * r) = (2 * p + r) * (2 * p + r) + 3 * (r * r) := by
    grind
  have hA : 0 <= (2 * p + r) * (2 * p + r) := sq_nonneg_int _
  by_cases hr : r = 0
  · subst r
    have hp : p ≠ 0 := by
      rcases h with hp | hr
      · exact hp
      · exact False.elim (hr rfl)
    have h1 := one_le_sq hp
    omega
  · have hr2 : 1 <= r * r := one_le_sq hr
    have h3 : 3 <= 3 * (r * r) := by
      have := Int.mul_le_mul_of_nonneg_left hr2 (show (0 : Int) <= 3 by decide)
      simpa using this
    omega

theorem base39_aux (A B C p q r s : Int)
    (h0 : 0 <= 2 * B) (h1 : 2 * B <= A) (h2 : A <= C)
    (hdet : p * s - q * r = 1 ∨ p * s - q * r = -1) :
    2 * (A - B + C) <= Fplus A B C p q r s := by
  let X : Int := p * p + p * r + r * r
  let Z : Int := q * q + q * s + s * s
  let Y : Int := 2 * p * q + 2 * r * s + p * s + q * r
  let D : Int := p * s - q * r
  have hdetD : D = 1 ∨ D = -1 := hdet
  have hD2 : D * D = 1 := by
    rcases hdetD with h | h <;> rw [h] <;> decide
  have heis : 4 * X * Z - Y * Y = 3 := by
    have h := eisenstein_identity p q r s
    change 4 * X * Z - Y * Y = 3 * D * D at h
    rw [h]
    have h3 : 3 * D * D = 3 := by grind
    exact h3
  have hA0 : 0 <= A := by omega
  have hB0 : 0 <= B := by omega
  have hpr : p ≠ 0 ∨ r ≠ 0 := by
    by_cases hp : p = 0
    · by_cases hr : r = 0
      · subst p; subst r
        have hz : D = 0 := by unfold D; omega
        rcases hdetD with h | h <;> omega
      · exact Or.inr hr
    · exact Or.inl hp
  have hqs : q ≠ 0 ∨ s ≠ 0 := by
    by_cases hq : q = 0
    · by_cases hs : s = 0
      · subst q; subst s
        have hz : D = 0 := by unfold D; omega
        rcases hdetD with h | h <;> omega
      · exact Or.inr hs
    · exact Or.inl hq
  have hX1 : 1 <= X := eisenstein_norm_ge_one p r hpr
  have hZ1 : 1 <= Z := eisenstein_norm_ge_one q s hqs
  have hG : Fplus A B C p q r s = 2 * (A * X + B * Y + C * Z) := by
    rw [Fplus_expand]
  rw [hG]
  suffices hmain : A - B + C <= A * X + B * Y + C * Z by omega
  by_cases hY : 0 <= Y
  · have hBY : 0 <= B * Y := Int.mul_nonneg hB0 hY
    have hAX : A <= A * X := by
      have h := Int.mul_le_mul_of_nonneg_left hX1 hA0
      simpa using h
    have hCZ : C <= C * Z := by
      have h := Int.mul_le_mul_of_nonneg_left hZ1 (by omega : 0 <= C)
      simpa using h
    omega
  · have hYneg : Y < 0 := by omega
    let k : Int := -Y
    have hYeq : Y = -k := by unfold k; omega
    have hk1 : 1 <= k := by unfold k; omega
    have hkk : Y * Y = k * k := by rw [hYeq]; grind
    have hk2eq : k * k = 4 * X * Z - 3 := by omega
    let S : Int := 2 * X + 2 * Z - 3
    have hSpos : 0 < S := by unfold S; omega
    have hdiff : S * S - k * k
        = 4 * ((X - 1) * (X - 1) + (Z - 1) * (Z - 1) + (X - 1) * (Z - 1)) := by
      rw [hk2eq]
      unfold S
      grind
    have hx0 : 0 <= X - 1 := by omega
    have hz0 : 0 <= Z - 1 := by omega
    have hxx : 0 <= (X - 1) * (X - 1) := sq_nonneg_int _
    have hzz : 0 <= (Z - 1) * (Z - 1) := sq_nonneg_int _
    have hxz : 0 <= (X - 1) * (Z - 1) := Int.mul_nonneg hx0 hz0
    have hsum : 0 <= (X - 1) * (X - 1) + (Z - 1) * (Z - 1) + (X - 1) * (Z - 1) := by omega
    have hS2 : 0 <= S * S - k * k := by
      rw [hdiff]
      exact Int.mul_nonneg (show (0 : Int) <= 4 by decide) hsum
    have hprod : (S - k) * (S + k) = S * S - k * k := by grind
    have hSk : 0 <= S - k := by
      by_cases hcase : 0 <= S - k
      · exact hcase
      · have hneg : S - k < 0 := by omega
        have hpos : 0 < S + k := by omega
        have hlt : (S - k) * (S + k) < 0 := Int.mul_neg_of_neg_of_pos hneg hpos
        omega
    have hkS : k <= S := by omega
    have hk2 : k - 1 <= 2 * (X + Z - 2) := by unfold S at hkS; omega
    have hkB : 2 * (B * (k - 1)) <= A * (k - 1) := by
      have h := Int.mul_le_mul_of_nonneg_right h1 (show 0 <= k - 1 by omega)
      have heq : (2 * B) * (k - 1) = 2 * (B * (k - 1)) := by grind
      omega
    have hAk : A * (k - 1) <= A * (2 * (X + Z - 2)) :=
      Int.mul_le_mul_of_nonneg_left hk2 hA0
    have heqA : A * (2 * (X + Z - 2)) = 2 * (A * (X + Z - 2)) := by grind
    have h2B : 2 * (B * (k - 1)) <= 2 * (A * (X + Z - 2)) := by omega
    have hBk : B * (k - 1) <= A * (X + Z - 2) := by omega
    have hCX : A * (Z - 1) <= C * (Z - 1) :=
      Int.mul_le_mul_of_nonneg_right h2 hz0
    have hdist : A * (X + Z - 2) = A * (X - 1) + A * (Z - 1) := by grind
    have hpos : 0 <= A * (X - 1) + C * (Z - 1) - B * (k - 1) := by omega
    rw [hYeq]
    have htarget : A * X + B * (-k) + C * Z - (A - B + C)
        = A * (X - 1) + C * (Z - 1) - B * (k - 1) := by grind
    omega

theorem sq_ge_four_of_le {x : Int} (h : 2 <= x) : 4 <= x * x := by
  have h1 : 2 * 2 <= x * x := Int.mul_le_mul h h (by omega) (by omega)
  simpa using h1

theorem sq_ge_four_of_le_neg {x : Int} (h : x <= -2) : 4 <= x * x := by
  have hn : 2 <= -x := by omega
  have h1 : 2 * 2 <= (-x) * (-x) := Int.mul_le_mul hn hn (by omega) (by omega)
  rw [Int.neg_mul_neg] at h1
  simpa using h1

theorem sq_not_two (x : Int) : x * x ≠ 2 := by
  intro h
  have hb : -1 <= x ∧ x <= 1 := by
    constructor
    · by_cases h2 : x <= -2
      · have := sq_ge_four_of_le_neg h2; omega
      · omega
    · by_cases h2 : 2 <= x
      · have := sq_ge_four_of_le h2; omega
      · omega
  have hc : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  rcases hc with rfl | rfl | rfl <;> omega

theorem sq_not_five (x : Int) : x * x ≠ 5 := by
  intro h
  have hb : -2 <= x ∧ x <= 2 := by
    constructor
    · by_cases h3 : x <= -3
      · have hn : 3 <= -x := by omega
        have h4 : 3 * 3 <= (-x) * (-x) := Int.mul_le_mul hn hn (by omega) (by omega)
        rw [Int.neg_mul_neg] at h4
        omega
      · omega
    · by_cases h3 : 3 <= x
      · have h4 : 3 * 3 <= x * x := Int.mul_le_mul h3 h3 (by omega) (by omega)
        omega
      · omega
  have hc : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> omega

theorem sq_not_bad_small2 (k : Int) :
    k * k ≠ 8 ∧ k * k ≠ 12 ∧ k * k ≠ 20 ∧ k * k ≠ 24 := by
  have bound : ∀ n : Int, n <= 24 -> k * k = n -> -5 <= k ∧ k <= 5 := by
    intro n hn hkn
    constructor
    · by_cases h : k <= -6
      · have hn6 : 6 <= -k := by omega
        have h36 : 6 * 6 <= (-k) * (-k) := Int.mul_le_mul hn6 hn6 (by omega) (by omega)
        rw [Int.neg_mul_neg] at h36
        omega
      · omega
    · by_cases h : 6 <= k
      · have h36 : 6 * 6 <= k * k := Int.mul_le_mul h h (by omega) (by omega)
        omega
      · omega
  have finish : ∀ n : Int, (n = 8 ∨ n = 12 ∨ n = 20 ∨ n = 24) -> k * k ≠ n := by
    intro n hn hkn
    have hbk := bound n (by rcases hn with h | h | h | h <;> omega) hkn
    have hc : k = -5 ∨ k = -4 ∨ k = -3 ∨ k = -2 ∨ k = -1 ∨ k = 0 ∨
        k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hn with h | h | h | h <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact finish 8 (by omega)
  · exact finish 12 (by omega)
  · exact finish 20 (by omega)
  · exact finish 24 (by omega)


theorem sq_not_bad_small (k : Int) :
    k * k ≠ 8 ∧ k * k ≠ 12 ∧ k * k ≠ 20 ∧ k * k ≠ 24 := by
  exact sq_not_bad_small2 k

theorem eisenstein_minus_ne_two (p r : Int) : p * p - p * r + r * r ≠ 2 := by
  intro h
  have h4 : 4 * (p * p - p * r + r * r) = (2 * p - r) * (2 * p - r) + 3 * (r * r) := by
    grind
  have hA0 : 0 <= (2 * p - r) * (2 * p - r) := sq_nonneg_int _
  have hr_le1 : r <= 1 := by
    by_cases h2 : 2 <= r
    · have hs : 4 <= r * r := sq_ge_four_of_le h2
      omega
    · omega
  have hr_ge1 : -1 <= r := by
    by_cases h2 : r <= -2
    · have hs : 4 <= r * r := sq_ge_four_of_le_neg h2
      omega
    · omega
  have hcases : r = -1 ∨ r = 0 ∨ r = 1 := by omega
  rcases hcases with hr | hr | hr
  · subst r
    have h5 : (2 * p + 1) * (2 * p + 1) = 5 := by grind
    exact sq_not_five (2 * p + 1) h5
  · subst r
    have hp2 : p * p = 2 := by grind
    exact sq_not_two p hp2
  · subst r
    have h5 : (2 * p - 1) * (2 * p - 1) = 5 := by grind
    exact sq_not_five (2 * p - 1) h5

def Fminus (A B C p q r s : Int) : Int :=
  Q A B C p q + Q A B C r s + Q A B C (p - r) (q - s)

theorem Fminus_expand (A B C p q r s : Int) :
    Fminus A B C p q r s
      = 2 * (A * (p * p - p * r + r * r)
           + B * (2 * p * q + 2 * r * s - p * s - q * r)
           + C * (q * q - q * s + s * s)) := by
  unfold Fminus Q
  grind

theorem eisenstein_minus_identity (p q r s : Int) :
    4 * (p * p - p * r + r * r) * (q * q - q * s + s * s)
      - (2 * p * q + 2 * r * s - p * s - q * r)
          * (2 * p * q + 2 * r * s - p * s - q * r)
    = 3 * (p * s - q * r) * (p * s - q * r) := by
  have h := eisenstein_identity p q (-r) (-s)
  grind

theorem eisenstein_minus_norm_ge_one (p r : Int) (h : p ≠ 0 ∨ r ≠ 0) :
    1 <= p * p - p * r + r * r := by
  have h4 : 4 * (p * p - p * r + r * r) = (2 * p - r) * (2 * p - r) + 3 * (r * r) := by
    grind
  have hA : 0 <= (2 * p - r) * (2 * p - r) := sq_nonneg_int _
  by_cases hr : r = 0
  · subst r
    have hp : p ≠ 0 := by
      rcases h with hp | hr
      · exact hp
      · exact False.elim (hr rfl)
    have h1 := one_le_sq hp
    omega
  · have hr2 : 1 <= r * r := one_le_sq hr
    have h3 : 3 <= 3 * (r * r) := by
      have := Int.mul_le_mul_of_nonneg_left hr2 (show (0 : Int) <= 3 by decide)
      simpa using this
    omega

theorem lt_of_sq_lt_sq {a b : Int} (ha : 0 <= a) (hb : 0 <= b) (h : a * a < b * b) : a < b := by
  by_cases hab : a < b
  · exact hab
  · have hba : b <= a := by omega
    have hle : b * b <= a * a := Int.mul_le_mul hba hba hb ha
    omega

theorem base66_det2_aux (A B C p q r s : Int)
    (h0 : 0 <= 2 * B) (h1 : 2 * B <= A) (h2 : A <= C)
    (hdet : p * s - q * r = 2 ∨ p * s - q * r = -2) :
    2 * (3 * A + C) <= Fminus A B C p q r s := by
  let X : Int := p * p - p * r + r * r
  let Z : Int := q * q - q * s + s * s
  let Y : Int := 2 * p * q + 2 * r * s - p * s - q * r
  let D : Int := p * s - q * r
  have hdetD : D = 2 ∨ D = -2 := hdet
  have hD2 : D * D = 4 := by
    rcases hdetD with h | h <;> rw [h] <;> decide
  have heis : 4 * X * Z - Y * Y = 12 := by
    have h := eisenstein_minus_identity p q r s
    change 4 * X * Z - Y * Y = 3 * D * D at h
    rw [h]
    have h3 : 3 * D * D = 12 := by grind
    exact h3
  have hA0 : 0 <= A := by omega
  have hB0 : 0 <= B := by omega
  have hpr : p ≠ 0 ∨ r ≠ 0 := by
    by_cases hp : p = 0
    · by_cases hr : r = 0
      · subst p; subst r
        have hz : D = 0 := by unfold D; omega
        rcases hdetD with h | h <;> omega
      · exact Or.inr hr
    · exact Or.inl hp
  have hqs : q ≠ 0 ∨ s ≠ 0 := by
    by_cases hq : q = 0
    · by_cases hs : s = 0
      · subst q; subst s
        have hz : D = 0 := by unfold D; omega
        rcases hdetD with h | h <;> omega
      · exact Or.inr hs
    · exact Or.inl hq
  have hX1 : 1 <= X := eisenstein_minus_norm_ge_one p r hpr
  have hZ1 : 1 <= Z := eisenstein_minus_norm_ge_one q s hqs
  have hXne2 : X ≠ 2 := eisenstein_minus_ne_two p r
  have hG : Fminus A B C p q r s = 2 * (A * X + B * Y + C * Z) := by
    rw [Fminus_expand]
  rw [hG]
  suffices hmain : 3 * A + C <= A * X + B * Y + C * Z by omega
  by_cases hY : 0 <= Y
  · have hBY : 0 <= B * Y := Int.mul_nonneg hB0 hY
    by_cases hXe : X = 1
    · have hYsq : 0 <= Y * Y := sq_nonneg_int Y
      have hZeq : 4 * Z = 12 + Y * Y := by rw [hXe] at heis; omega
      have hZ3 : 3 <= Z := by omega
      have hCZ : 3 * C <= C * Z := by
        have h := Int.mul_le_mul_of_nonneg_left hZ3 (by omega : 0 <= C)
        have : C * 3 = 3 * C := by grind
        omega
      have hCA : 3 * A + C <= A + 3 * C := by omega
      rw [hXe]
      omega
    · have hX3 : 3 <= X := by omega
      have hAX : 3 * A <= A * X := by
        have h := Int.mul_le_mul_of_nonneg_left hX3 hA0
        have : A * 3 = 3 * A := by grind
        omega
      have hCZ : C <= C * Z := by
        have h := Int.mul_le_mul_of_nonneg_left hZ1 (by omega : 0 <= C)
        simpa using h
      omega
  · have hYneg : Y < 0 := by omega
    let k : Int := -Y
    have hYeq : Y = -k := by unfold k; omega
    have hk1 : 1 <= k := by unfold k; omega
    have hkk : Y * Y = k * k := by rw [hYeq]; grind
    have hk2eq : k * k = 4 * X * Z - 12 := by omega
    by_cases hXe : X = 1
    · have h4Z : 4 * Z = k * k + 12 := by rw [hXe] at hk2eq; omega
      have hk_ge2 : 2 <= k := by
        by_cases hkone : k = 1
        · rw [hkone] at h4Z
          omega
        · omega
      have h2k : 2 * k <= k * k := by
        have := Int.mul_le_mul_of_nonneg_right hk_ge2 (by omega : 0 <= k)
        simpa [Int.mul_comm] using this
      have hZbound : k <= 2 * (Z - 3) := by omega
      have hkB : 2 * (B * k) <= A * k := by
        have h := Int.mul_le_mul_of_nonneg_right h1 (by omega : 0 <= k)
        have heq : (2 * B) * k = 2 * (B * k) := by grind
        omega
      have hAk : A * k <= A * (2 * (Z - 3)) :=
        Int.mul_le_mul_of_nonneg_left hZbound hA0
      have heqA : A * (2 * (Z - 3)) = 2 * (A * (Z - 3)) := by grind
      have h2B : 2 * (B * k) <= 2 * (A * (Z - 3)) := by omega
      have hBk : B * k <= A * (Z - 3) := by omega
      have hZ0 : 0 <= Z - 1 := by omega
      have hCZ : A * (Z - 1) <= C * (Z - 1) :=
        Int.mul_le_mul_of_nonneg_right h2 hZ0
      have hZ3 : 0 <= Z - 3 := by omega
      have hpos : 0 <= C * (Z - 1) - 2 * A - B * k := by
        have hA_drop : A * (Z - 3) <= C * (Z - 1) - 2 * A := by
          have hgoal : A * (Z - 3) = A * (Z - 1) - 2 * A := by grind
          omega
        omega
      have hCZeq : C * Z - C = C * (Z - 1) := by grind
      have hposZ : 0 <= C * Z - C - 2 * A - B * k := by omega
      rw [hXe, hYeq]
      grind
    · have hX3 : 3 <= X := by omega
      have hSle : k <= 2 * (X + Z - 4) := by
        by_cases hS : 8 <= X + Z
        · have hcross : 4 * X * Z <= (X + Z) * (X + Z) := by
            have hsq : 0 <= (X - Z) * (X - Z) := sq_nonneg_int (X - Z)
            grind
          have hk2lt : k * k < (X + Z) * (X + Z) := by omega
          have hklt : k < X + Z :=
            lt_of_sq_lt_sq (by omega) (by omega) hk2lt
          omega
        · have hSsmall : X + Z <= 7 := by omega
          have hcases : (X = 3 ∧ Z = 1) ∨ (X = 3 ∧ Z = 2) ∨ (X = 3 ∧ Z = 3) ∨
              (X = 3 ∧ Z = 4) ∨ (X = 4 ∧ Z = 1) ∨ (X = 4 ∧ Z = 2) ∨
              (X = 4 ∧ Z = 3) ∨ (X = 5 ∧ Z = 1) ∨ (X = 5 ∧ Z = 2) ∨
              (X = 6 ∧ Z = 1) := by omega
          rcases hcases with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
          · rcases hc with ⟨hXc, hZc⟩; rw [hXc, hZc] at hk2eq ⊢
            have h1k : 1 <= k * k := Int.mul_le_mul hk1 hk1 (by omega) (by omega)
            omega
          · rcases hc with ⟨hXc, hZc⟩; rw [hXc, hZc] at hk2eq
            exact False.elim ((sq_not_bad_small k).2.1 hk2eq)
          · rcases hc with ⟨hXc, hZc⟩; rw [hXc, hZc] at hk2eq
            have hk24 : k * k = 24 := by omega
            exact False.elim ((sq_not_bad_small k).2.2.2 hk24)
          · rcases hc with ⟨hXc, hZc⟩; rw [hXc, hZc] at hk2eq ⊢
            by_cases h7 : 7 <= k
            · have h49 : 49 <= k * k := Int.mul_le_mul h7 h7 (by omega) (by omega)
              omega
            · omega
          · rcases hc with ⟨hXc, hZc⟩; rw [hXc, hZc] at hk2eq ⊢
            by_cases h3 : 3 <= k
            · have h9 : 9 <= k * k := Int.mul_le_mul h3 h3 (by omega) (by omega)
              omega
            · omega
          · rcases hc with ⟨hXc, hZc⟩; rw [hXc, hZc] at hk2eq
            exact False.elim ((sq_not_bad_small k).2.2.1 hk2eq)
          · rcases hc with ⟨hXc, hZc⟩; rw [hXc, hZc] at hk2eq ⊢
            by_cases h7 : 7 <= k
            · have h49 : 49 <= k * k := Int.mul_le_mul h7 h7 (by omega) (by omega)
              omega
            · omega
          · rcases hc with ⟨hXc, hZc⟩; rw [hXc, hZc] at hk2eq
            exact False.elim ((sq_not_bad_small k).1 hk2eq)
          · rcases hc with ⟨hXc, hZc⟩; rw [hXc, hZc] at hk2eq
            have hk28 : k * k = 28 := by omega
            by_cases h6 : 6 <= k
            · have h36 : 36 <= k * k := Int.mul_le_mul h6 h6 (by omega) (by omega)
              omega
            · have hk5 : k <= 5 := by omega
              have h25 : k * k <= 5 * 5 := Int.mul_le_mul hk5 hk5 (by omega) (by omega)
              omega
          · rcases hc with ⟨hXc, hZc⟩; rw [hXc, hZc] at hk2eq
            exact False.elim ((sq_not_bad_small k).2.1 hk2eq)
      have hkB : 2 * (B * k) <= A * k := by
        have h := Int.mul_le_mul_of_nonneg_right h1 (by omega : 0 <= k)
        have heq : (2 * B) * k = 2 * (B * k) := by grind
        omega
      have hAk : A * k <= A * (2 * (X + Z - 4)) :=
        Int.mul_le_mul_of_nonneg_left hSle hA0
      have heqA : A * (2 * (X + Z - 4)) = 2 * (A * (X + Z - 4)) := by grind
      have h2B : 2 * (B * k) <= 2 * (A * (X + Z - 4)) := by omega
      have hBk : B * k <= A * (X + Z - 4) := by omega
      have hX30 : 0 <= X - 3 := by omega
      have hZ10 : 0 <= Z - 1 := by omega
      have hAX3 : 3 * A <= A * X := by
        have h := Int.mul_le_mul_of_nonneg_left hX3 hA0
        have : A * 3 = 3 * A := by grind
        omega
      have hCZ : A * (Z - 1) <= C * (Z - 1) :=
        Int.mul_le_mul_of_nonneg_right h2 hZ10
      have hdist : A * (X - 3) + A * (Z - 1) = A * (X + Z - 4) := by grind
      have hpos : 0 <= A * (X - 3) + C * (Z - 1) - B * k := by omega
      rw [hYeq]
      have htarget : A * X + B * (-k) + C * Z - (3 * A + C)
          = A * (X - 3) + C * (Z - 1) - B * k := by grind
      omega


-- The seven Gauss-reduced index-2 sublattice bases: exact Phi = Fminus / 2.
theorem phi_LA_1 (A B C : Int) (h0 : 0 <= 2 * B) (h1 : 2 * B <= A) (h2 : A <= C) :
    2 * (3 * A + C) <= Fminus A B C 0 1 (-2) 1 := by
  have h : Fminus A B C 0 1 (-2) 1 = 2 * (4 * A - 2 * B + C) := by
    rw [Fminus_expand]; grind
  omega

theorem phi_LA_2 (A B C : Int) (h0 : 0 <= 2 * B) (h1 : 2 * B <= A) (h2 : A <= C) :
    2 * (3 * A + C) <= Fminus A B C 0 1 2 0 := by
  have h : Fminus A B C 0 1 2 0 = 2 * (4 * A - 2 * B + C) := by
    rw [Fminus_expand]; grind
  omega

theorem phi_LA_3 (A B C : Int) (h0 : 0 <= 2 * B) (h1 : 2 * B <= A) (h2 : A <= C) :
    2 * (3 * A + C) <= Fminus A B C 2 0 0 1 := by
  have h : Fminus A B C 2 0 0 1 = 2 * (4 * A - 2 * B + C) := by
    rw [Fminus_expand]; grind
  omega

theorem phi_LB_1 (A B C : Int) (h0 : 0 <= 2 * B) (h1 : 2 * B <= A) (h2 : A <= C) :
    2 * (3 * A + C) <= Fminus A B C 1 0 0 2 := by
  have h : Fminus A B C 1 0 0 2 = 2 * (4 * C - 2 * B + A) := by
    rw [Fminus_expand]; grind
  omega

theorem phi_LB_2 (A B C : Int) (h0 : 0 <= 2 * B) (h1 : 2 * B <= A) (h2 : A <= C) :
    2 * (3 * A + C) <= Fminus A B C 1 0 1 (-2) := by
  have h : Fminus A B C 1 0 1 (-2) = 2 * (4 * C - 2 * B + A) := by
    rw [Fminus_expand]; grind
  omega

theorem phi_LC_1 (A B C : Int) :
    Fminus A B C (-1) 1 1 1 = 2 * (3 * A + C) := by
  rw [Fminus_expand]; grind

theorem phi_LC_2 (A B C : Int) :
    Fminus A B C (-1) 1 (-2) 0 = 2 * (3 * A + C) := by
  rw [Fminus_expand]; grind

-- Exact Gauss-domain boundary: u=1/2 and u^2+H^2 >= 1 imply 4 H^2 >= 3.
theorem domain_boundary_cleared (U H D : Int) (hD : 0 < D)
    (hu : 2 * U = D) (hdom : D * D <= U * U + H * H) :
    3 * D * D <= 4 * H * H := by
  have h4u : 4 * (U * U) = D * D := by
    calc 4 * (U * U) = (2 * U) * (2 * U) := by grind
      _ = D * D := by rw [hu]
  have hmul : 4 * (D * D) <= 4 * (U * U + H * H) :=
    Int.mul_le_mul_of_nonneg_left hdom (by decide)
  grind

-- Exact seam continuity e = 1/H = 1/3 iff H = 3 (rational form).
theorem seam_iff (H : Rat) (hH : H ≠ 0) : (1 / H = 1 / 3 ↔ H = 3) := by
  grind

-- Cleared-denominator form of the (3;9) swap bound:
-- for H=N/D>0 with 4 H^2 >= 3, x=1/(4H)=D/(4N) satisfies D < 2N,
-- i.e. x < 1/2 and (strictly) x < 1 - x.
theorem swap_strict_cleared (N D : Int) (hN : 0 < N) (hD : 0 < D)
    (hdom : 3 * D * D <= 4 * N * N) : D < 2 * N := by
  by_cases h : 2 * N <= D
  · have hsq : (2 * N) * (2 * N) <= D * D :=
      Int.mul_le_mul h h (by omega) (by omega)
    have hD2 : 0 < D * D := Int.mul_pos hD hD
    have hdom4 : 3 * (D * D) <= 4 * (N * N) := by grind
    have hsq4 : 4 * (N * N) = (2 * N) * (2 * N) := by grind
    omega
  · omega

-- Exact positivity of the certified pure-Arb 4-chip margin 167553 / 10^6.
theorem chip_margin_pos : (0 : Rat) < 167553 / 1000000 := by
  grind


end Nobili
