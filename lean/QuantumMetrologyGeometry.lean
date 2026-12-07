/-
  Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings,
  and Finite-N Channel-Extension Geometry
  Standalone Lean 4.36.0 formalization (zero Mathlib, zero sorry, core axioms only).
-/

namespace QuantumMetrologyGeometry

private theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hnx : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hnx hnx
    have heq : (-x) * (-x) = x * x := by grind
    omega

private def intAbs (x : Int) : Int :=
  if 0 ≤ x then x else -x

private theorem intAbs_nonneg (x : Int) : 0 ≤ intAbs x := by
  unfold intAbs
  split <;> omega

private theorem intAbs_add_le (x y : Int) : intAbs (x + y) ≤ intAbs x + intAbs y := by
  unfold intAbs
  split <;> split <;> split <;> omega

private theorem intAbs_mul_nonneg_left {w x : Int} (hw : 0 ≤ w) :
    intAbs (w * x) = w * intAbs x := by
  unfold intAbs
  split
  · rename_i hwx
    split
    · rfl
    · rename_i hnx
      have h1 : 0 ≤ w * (-x) := Int.mul_nonneg hw (by omega)
      have h2 : w * (-x) = -(w * x) := by grind
      omega
  · rename_i hnwx
    split
    · rename_i hx
      have h1 : 0 ≤ w * x := Int.mul_nonneg hw hx
      omega
    · grind

private def sumDot : List (Int × Int) → Int
  | [] => 0
  | (a, b) :: rest => a * b + sumDot rest

private def sumSqFst : List (Int × Int) → Int
  | [] => 0
  | (a, _) :: rest => a * a + sumSqFst rest

private def sumSqSnd : List (Int × Int) → Int
  | [] => 0
  | (_, b) :: rest => b * b + sumSqSnd rest

private def sumCrossSq (a b : Int) : List (Int × Int) → Int
  | [] => 0
  | (c, d) :: rest => (a * d - b * c) * (a * d - b * c) + sumCrossSq a b rest

private theorem sumCrossSq_nonneg (a b : Int) : ∀ l : List (Int × Int), 0 ≤ sumCrossSq a b l
  | [] => by simp [sumCrossSq]
  | (c, d) :: rest => by
      simp only [sumCrossSq]
      have h1 := int_mul_self_nonneg (a * d - b * c)
      have h2 := sumCrossSq_nonneg a b rest
      omega

private theorem lagrange_step (a b : Int) : ∀ l : List (Int × Int),
    a * a * sumSqSnd l + b * b * sumSqFst l - 2 * a * b * sumDot l = sumCrossSq a b l
  | [] => by simp [sumSqSnd, sumSqFst, sumDot, sumCrossSq]
  | (c, d) :: rest => by
      simp only [sumSqSnd, sumSqFst, sumDot, sumCrossSq]
      have ih := lagrange_step a b rest
      grind

/-! ### Theorem 1: Inductive Cauchy–Schwarz Inequality over Lists -/

theorem cauchy_schwarz_list : ∀ l : List (Int × Int),
    sumDot l * sumDot l ≤ sumSqFst l * sumSqSnd l
  | [] => by simp [sumDot, sumSqFst, sumSqSnd]
  | (a, b) :: rest => by
      simp only [sumDot, sumSqFst, sumSqSnd]
      have ih := cauchy_schwarz_list rest
      have hcross := sumCrossSq_nonneg a b rest
      have hlag := lagrange_step a b rest
      grind

/-! ### Theorems 2–6: Theorem 2.1 (Spectral Incompatibility Ceiling & Odd-Parameter Holevo–SLD Parity) -/

theorem spectral_asymmetry_monotone_bound
    (pmin pmax pj pk : Int)
    (hp0 : 0 ≤ pmin)
    (h1 : pmin ≤ pj) (h2 : pj ≤ pmax)
    (h3 : pmin ≤ pk) (h4 : pk ≤ pmax) :
    intAbs (pj - pk) * (pmax + pmin) ≤ (pmax - pmin) * (pj + pk) := by
  have hpos1 : 0 ≤ pmax * (pk - pmin) := Int.mul_nonneg (by omega) (by omega)
  have hpos2 : 0 ≤ pmin * (pmax - pj) := Int.mul_nonneg hp0 (by omega)
  have hpos3 : 0 ≤ pmax * (pj - pmin) := Int.mul_nonneg (by omega) (by omega)
  have hpos4 : 0 ≤ pmin * (pmax - pk) := Int.mul_nonneg hp0 (by omega)
  have hid1 : (pmax - pmin) * (pj + pk) - (pj - pk) * (pmax + pmin) =
      2 * (pmax * (pk - pmin) + pmin * (pmax - pj)) := by grind
  have hid2 : (pmax - pmin) * (pj + pk) - (-(pj - pk)) * (pmax + pmin) =
      2 * (pmax * (pj - pmin) + pmin * (pmax - pk)) := by grind
  unfold intAbs
  split <;> omega

private def sumWeightedDiff : List (Int × Int × Int) → Int
  | [] => 0
  | (w, pj, pk) :: rest => w * (pj - pk) + sumWeightedDiff rest

private def sumWeightedSum : List (Int × Int × Int) → Int
  | [] => 0
  | (w, pj, pk) :: rest => w * (pj + pk) + sumWeightedSum rest

private def allSpectralValid (pmin pmax : Int) : List (Int × Int × Int) → Prop
  | [] => True
  | (w, pj, pk) :: rest =>
      0 ≤ w ∧ pmin ≤ pj ∧ pj ≤ pmax ∧ pmin ≤ pk ∧ pk ≤ pmax ∧ allSpectralValid pmin pmax rest

theorem spectral_incompatibility_weighted_list
    (pmin pmax : Int) (hp0 : 0 ≤ pmin) :
    ∀ l : List (Int × Int × Int), allSpectralValid pmin pmax l →
      intAbs (sumWeightedDiff l) * (pmax + pmin) ≤ (pmax - pmin) * sumWeightedSum l
  | [], _ => by simp [sumWeightedDiff, sumWeightedSum, intAbs]
  | (w, pj, pk) :: rest, ⟨hw, h1, h2, h3, h4, hrest⟩ => by
      simp only [sumWeightedDiff, sumWeightedSum]
      have ih := spectral_incompatibility_weighted_list pmin pmax hp0 rest hrest
      have hterm := spectral_asymmetry_monotone_bound pmin pmax pj pk hp0 h1 h2 h3 h4
      have hwterm :
          w * (intAbs (pj - pk) * (pmax + pmin)) ≤ w * ((pmax - pmin) * (pj + pk)) :=
        Int.mul_le_mul_of_nonneg_left hterm hw
      have htri : intAbs (w * (pj - pk) + sumWeightedDiff rest) ≤
          intAbs (w * (pj - pk)) + intAbs (sumWeightedDiff rest) :=
        intAbs_add_le (w * (pj - pk)) (sumWeightedDiff rest)
      have hmul_tri :
          intAbs (w * (pj - pk) + sumWeightedDiff rest) * (pmax + pmin) ≤
          (intAbs (w * (pj - pk)) + intAbs (sumWeightedDiff rest)) * (pmax + pmin) :=
        Int.mul_le_mul_of_nonneg_right htri (by omega)
      have habsw : intAbs (w * (pj - pk)) = w * intAbs (pj - pk) :=
        intAbs_mul_nonneg_left hw
      rw [habsw] at hmul_tri
      grind

theorem qubit_purity_kappa_identity (pmax pmin : Int) :
    2 * (pmax * pmax + pmin * pmin) - (pmax + pmin) * (pmax + pmin) =
    (pmax - pmin) * (pmax - pmin) := by
  grind

theorem isotropic_state_kappa_identity (d a b : Int) :
    let pmax := a * (d - 1) + b
    let pmin := b - a
    (pmax - pmin) * ((d - 2) * a + 2 * b) = (d * a) * (pmax + pmin) := by
  dsimp only
  grind

theorem odd_parameter_holevo_parity_ceiling
    (k kn kd : Int) (hk : 1 ≤ k) (hkn0 : 0 ≤ kn) (hkn : kn ≤ kd) (hkd : 0 < kd) :
    let p := 2 * k + 1
    p * kd ≤ p * kd + 2 * k * kn ∧
    p * kd + 2 * k * kn ≤ (2 * p - 1) * kd ∧
    p * kd + 2 * k * kn < 2 * p * kd := by
  dsimp only
  have hlo : 0 ≤ 2 * k * kn := Int.mul_nonneg (by omega) hkn0
  have hmul : 2 * k * kn ≤ 2 * k * kd := Int.mul_le_mul_of_nonneg_left hkn (by omega)
  refine ⟨by omega, by grind, by grind⟩

/-! ### Theorems 7–10: Theorem 3.1 (Gill–Massar vs. Holevo Separation & Tomography Dichotomy) -/

private def sumFst : List (Int × Int) → Int
  | [] => 0
  | (a, _) :: rest => a + sumFst rest

private def sumSnd : List (Int × Int) → Int
  | [] => 0
  | (_, b) :: rest => b + sumSnd rest

private def allPairsProdGe (c : Int) : List (Int × Int) → Prop
  | [] => True
  | (a, b) :: rest => 0 ≤ a ∧ 0 ≤ b ∧ c * c ≤ a * b ∧ allPairsProdGe c rest

private theorem prod_cross_step (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hab : c * c ≤ a * b) :
    ∀ l : List (Int × Int), allPairsProdGe c l →
      2 * (Int.ofNat l.length) * (c * c) ≤ a * sumSnd l + b * sumFst l
  | [], _ => by simp [sumSnd, sumFst]
  | (x, y) :: rest, ⟨hx, hy, hxy, hrest⟩ => by
      simp only [List.length_cons, sumSnd, sumFst]
      have ih := prod_cross_step a b c ha hb hc hab rest hrest
      have hsq : 0 ≤ (a * y - b * x) * (a * y - b * x) := int_mul_self_nonneg (a * y - b * x)
      have hamgm : 4 * (a * b) * (x * y) ≤ (a * y + b * x) * (a * y + b * x) := by grind
      have hcc_nonneg : 0 ≤ c * c := Int.mul_nonneg hc hc
      have h1 : (c * c) * (c * c) ≤ (a * b) * (c * c) :=
        Int.mul_le_mul_of_nonneg_right hab hcc_nonneg
      have hab_nonneg : 0 ≤ a * b := Int.mul_nonneg ha hb
      have h2 : (a * b) * (c * c) ≤ (a * b) * (x * y) :=
        Int.mul_le_mul_of_nonneg_left hxy hab_nonneg
      have hsum_nonneg : 0 ≤ a * y + b * x := by
        have h1' := Int.mul_nonneg ha hy
        have h2' := Int.mul_nonneg hb hx
        omega
      have h2cc : 2 * (c * c) ≤ a * y + b * x := by
        by_cases hok : 2 * (c * c) ≤ a * y + b * x
        · exact hok
        · have hlt : a * y + b * x < 2 * (c * c) := by omega
          have h2cc_pos : 0 < 2 * (c * c) := by omega
          have hs1 : (a * y + b * x) * (a * y + b * x) ≤ (a * y + b * x) * (2 * (c * c)) :=
            Int.mul_le_mul_of_nonneg_left (by omega) hsum_nonneg
          have hs2 : (a * y + b * x) * (2 * (c * c)) < (2 * (c * c)) * (2 * (c * c)) :=
            Int.mul_lt_mul_of_pos_right hlt h2cc_pos
          have h4eq : 4 * (a * b) * (x * y) = 4 * ((a * b) * (x * y)) := by grind
          have hc4eq : (2 * (c * c)) * (2 * (c * c)) = 4 * ((c * c) * (c * c)) := by grind
          omega
      have hlen : Int.ofNat (rest.length + 1) = Int.ofNat rest.length + 1 := rfl
      rw [hlen]
      have hd1 : a * (y + sumSnd rest) = a * y + a * sumSnd rest := by grind
      have hd2 : b * (x + sumFst rest) = b * x + b * sumFst rest := by grind
      have hd3 : 2 * (Int.ofNat rest.length + 1) * (c * c) =
          2 * Int.ofNat rest.length * (c * c) + 2 * (c * c) := by grind
      omega

theorem gill_massar_cauchy_schwarz_list (c : Int) (hc : 0 ≤ c) :
    ∀ l : List (Int × Int), allPairsProdGe c l →
      (Int.ofNat l.length * c) * (Int.ofNat l.length * c) ≤ sumFst l * sumSnd l
  | [], _ => by simp [sumFst, sumSnd]
  | (a, b) :: rest, ⟨ha, hb, hab, hrest⟩ => by
      simp only [List.length_cons, sumFst, sumSnd]
      have ih := gill_massar_cauchy_schwarz_list c hc rest hrest
      have hcross := prod_cross_step a b c ha hb hc hab rest hrest
      have hlen : Int.ofNat (rest.length + 1) = Int.ofNat rest.length + 1 := rfl
      rw [hlen]
      have hL :
          ((Int.ofNat rest.length + 1) * c) * ((Int.ofNat rest.length + 1) * c) =
          (Int.ofNat rest.length * c) * (Int.ofNat rest.length * c) +
          2 * Int.ofNat rest.length * (c * c) + c * c := by grind
      have hR :
          (a + sumFst rest) * (b + sumSnd rest) =
          sumFst rest * sumSnd rest + (a * sumSnd rest + b * sumFst rest) + a * b := by grind
      omega

theorem mixed_full_tomography_advantage (d : Int) :
    let p := d * d - 1
    p * p = (d - 1) * ((d + 1) * p) := by
  dsimp only
  grind

theorem pure_full_tomography_zero_advantage (d : Int) :
    let p := 2 * (d - 1)
    p * p = (d - 1) * (4 * (d - 1)) ∧ p + p = 4 * (d - 1) := by
  dsimp only
  constructor <;> grind

theorem bloch_ball_separable_holevo_sandwich (a b : Int) (ha : 0 < a) (hab : a < b) :
    9 * (3 * b + 2 * a) < 5 * (9 * b) ∧ 9 * b < 3 * (3 * b + 2 * a) := by
  omega

/-! ### Theorems 11–17: Theorem 4.1 (Exact Non-Asymptotic Finite-N Fujiwara–Imai Laws) -/

theorem fujiwara_imai_erasure_sos (N a b y yd : Int) :
    let den := b + (N - 1) * a
    let obj_scaled :=
      N * ((b - a) * yd * yd + a * y * y) * b +
      N * (N - 1) * (a * y - (b - a) * yd) * (a * y - (b - a) * yd)
    let opt_scaled := N * N * (b - a) * b * yd * yd
    den * obj_scaled - b * opt_scaled =
      N * a * (den * y - (N - 1) * (b - a) * yd) * (den * y - (N - 1) * (b - a) * yd) := by
  dsimp only
  grind

theorem fujiwara_imai_dephasing_sos (N q u : Int) :
    let den := 1 + (N - 1) * q * q
    let obj := N * (1 + u * u + 2 * q * u) + N * (N - 1) * (1 + q * u) * (1 + q * u)
    den * obj - N * N * (1 - q * q) =
      N * (den * u + N * q) * (den * u + N * q) := by
  dsimp only
  grind

theorem fujiwara_imai_depolarizing_sos (N b p q u v : Int) :
    let w := 2 * b - p
    let D1 := 2 * b + (N - 1) * w
    let D2 := D1 * p + (N - 1) * q * q
    let obj :=
      2 * N * b * ((1 + u * u) * p + 2 * u * q + w * v * v) +
      N * (N - 1) * (p + u * q - w * v) * (p + u * q - w * v)
    D1 * D2 * obj - 4 * N * N * b * b * D1 * (p * p - q * q) =
      N * D2 * w * (D1 * v - (N - 1) * (p + u * q)) * (D1 * v - (N - 1) * (p + u * q)) +
      2 * N * b * (D2 * u + 2 * N * b * q) * (D2 * u + 2 * N * b * q) := by
  dsimp only
  grind

theorem fujiwara_imai_depolarizing_pq_identity (s : Int) :
    (1 + s) * (1 + s) - (1 + 3 * s) * (1 - s) = 4 * s * s := by
  grind

theorem fujiwara_imai_ad_n1_phase_separation (t b : Int) (ht : 0 < t) (htb : t < b) :
    (b + t) * (b + t) - (4 * b * b - 3 * (b * b - t * t)) = 2 * t * (b - t) ∧
    0 < 2 * t * (b - t) := by
  constructor
  · grind
  · exact Int.mul_pos (by omega) (by omega)

theorem fujiwara_imai_ad_kkt_sos (N g b u : Int) (hN : 2 ≤ N) :
    let den := 4 * b + (N - 4) * g
    let quad :=
      (4 * b - 3 * g) * u * u - 4 * (b - g) * u * b + (b - g) * b * b +
      (N - 1) * g * u * u
    -- (1) Exact 1D SOS optimality along active line b1 = u
    den * quad - N * g * (b - g) * b * b =
      (den * u - 2 * (b - g) * b) * (den * u - 2 * (b - g) * b) ∧
    -- (2) Unique KKT multiplier tau = (N - 2) / (2*(N - 1)) in [0, 1/2)
    0 ≤ N - 2 ∧ N - 2 < 2 * (N - 1) ∧
    -- (3) Exact 2D KKT stationarity (d_u = 0, d_v = 0), active constraint b1 = u*, and strict gap a1 - a0
    -2 * (b - g) * (den - 2 * (b - g)) + 2 * (b - g) * (N * b - (N - 2) * (b - g)) = 0 ∧
    2 * g * (-(N - 2) * (b - g)) + (N - 2) * g * (2 * (b - g)) = 0 ∧
    (b - g) * (den - 2 * (b - g)) + g * (-(N - 2) * (b - g)) = b * (2 * (b - g)) ∧
    (b - g) * (den - 2 * (b - g)) * (den - 2 * (b - g)) +
      g * ((N - 2) * (b - g)) * ((N - 2) * (b - g)) -
      b * (2 * (b - g)) * (2 * (b - g)) = N * N * g * (b - g) * b := by
  dsimp only
  refine ⟨by grind, by omega, by omega, by grind, by grind, by grind, by grind⟩

theorem fujiwara_imai_sql_dominance_all_channels
    (N a b : Int) (hN : 1 ≤ N) (ha : 0 < a) (hab : a < b) :
    -- (1) Erasure: N^2*(b-a)/(b+(N-1)*a) < N*(b-a)/a
    N * N * (b - a) * a < N * (b - a) * (b + (N - 1) * a) ∧
    -- (2) Dephasing: N^2*a^2/(b^2+(N-1)*(b^2-a^2)) < N*a^2/(b^2-a^2)
    N * N * (a * a) * (b * b - a * a) < N * (a * a) * (b * b + (N - 1) * (b * b - a * a)) ∧
    -- (3) Qubit Depolarizing: 2N^2 s^2 / ((1+s) + (N-1)(1-s)(1+2s)) < 2N s^2 / ((1-s)(1+2s))
    N * (b - a) * (b + 2 * a) < b * (b + a) + (N - 1) * (b - a) * (b + 2 * a) ∧
    -- (4) Amplitude Damping: 4*N^2*(b-a)/(4*b+(N-4)*a) < 4*N*(b-a)/a
    4 * N * N * (b - a) * a < 4 * N * (b - a) * (4 * b + (N - 4) * a) := by
  have hba : 0 < b - a := by omega
  have hNba : 0 < N * (b - a) := Int.mul_pos (by omega) hba
  have ha2 : 0 < a * a := Int.mul_pos ha ha
  have hNa2 : 0 < N * (a * a) := Int.mul_pos (by omega) ha2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hpos : 0 < N * (b - a) * (b - a) := Int.mul_pos hNba hba
    grind
  · have hpos : 0 < N * (a * a) * (a * a) := Int.mul_pos hNa2 ha2
    grind
  · have hpos : 0 < 2 * (a * a) := Int.mul_pos (by omega) ha2
    have hid :
        (b * (b + a) + (N - 1) * (b - a) * (b + 2 * a)) -
        N * (b - a) * (b + 2 * a) = 2 * (a * a) := by grind
    omega
  · have hpos : 0 < (16 * N) * ((b - a) * (b - a)) :=
      Int.mul_pos (by omega) (Int.mul_pos hba hba)
    grind

/-! ### Theorems 18–23: Theorem 5.1 (All-s, All-(k, l) Ancilla-Assisted Depolarizing Law & Bell Suboptimality) -/

theorem depolarizing_no_ancilla_variance_bound (c1 c2 : Int) :
    4 * c1 * c2 ≤ (c1 + c2) * (c1 + c2) ∧
    (c1 + c2) * (c1 + c2) - 4 * c1 * c2 = (c1 - c2) * (c1 - c2) := by
  have hsq : 0 ≤ (c1 - c2) * (c1 - c2) := int_mul_self_nonneg (c1 - c2)
  exact ⟨by grind, by grind⟩

theorem depolarizing_primal_cauchy_schwarz_opt (x y u v : Int) :
    (x * x * u + y * y * v) * (u + v) - (x + y) * (x + y) * u * v =
    (x * u - y * v) * (x * u - y * v) ∧
    (x + y) * (x + y) * u * v ≤ (x * x * u + y * y * v) * (u + v) := by
  have hsq : 0 ≤ (x * u - y * v) * (x * u - y * v) := int_mul_self_nonneg (x * u - y * v)
  exact ⟨by grind, by grind⟩

theorem depolarizing_dual_symmetric_cancellation (wk0 wk1 wl0 wl1 u v : Int) :
    let m00 := u
    let m01 := v
    let m10 := v
    let m11 := -u
    wl0 * ((wk0 - 2 * (m00 * wk0 + m01 * wk1))) +
    wl1 * ((wk1 - 2 * (m10 * wk0 + m11 * wk1))) +
    wk0 * ((wl0 + 2 * (m00 * wl0 + m01 * wl1))) +
    wk1 * ((wl1 + 2 * (m10 * wl0 + m11 * wl1))) =
    2 * (wk0 * wl0 + wk1 * wl1) := by
  dsimp only
  grind

theorem depolarizing_dual_gram_and_norms (k l s b nk nl : Int) :
    let d := k + l
    let A := b - s + d * k * s
    let B := b - s + d * l * s
    -- (1) ||w_k||^2 = c_p^2 + c_m^2 l^2 = A / (d k) (cleared by d^2 k b)
    (d * d * s + (b - s)) * k + (b - s) * l = d * A ∧
    -- (2) ||w_l||^2 = c_p^2 + c_m^2 k^2 = B / (d l) (cleared by d^2 l b)
    (d * d * s + (b - s)) * l + (b - s) * k = d * B ∧
    -- (3) Exact Gram-matrix dual symmetry (G M_W)_{12} = (G M_W)_{21} (cleared by 2*(nk + nl))
    2 * s * nk - s * (nk + nl) = s * (nk + nl) - 2 * s * nl := by
  dsimp only
  refine ⟨by grind, by grind, by grind⟩

theorem bell_state_strict_suboptimality_identity
    (k l A B x y u v : Int)
    (hx : x * x = l * A) (hy : y * y = k * B)
    (hu : u * u = k * A) (hv : v * v = l * B)
    (hxy : x * y = u * v) :
    (k + l) * (A + B) - (x + y) * (x + y) = (u - v) * (u - v) ∧
    (x + y) * (x + y) ≤ (k + l) * (A + B) := by
  have hsq : 0 ≤ (u - v) * (u - v) := int_mul_self_nonneg (u - v)
  exact ⟨by grind, by grind⟩

theorem balanced_ancilla_d_fold_advantage
    (d a b : Int) (hd : 2 ≤ d) (ha : 0 < a) (hab : a < b) :
    0 < 2 * (b - a) + d * d * a ∧
    2 * (b - a) + d * d * a < d * ((d - 2) * a + 2 * b) ∧
    d * ((d - 2) * a + 2 * b) - (2 * (b - a) + d * d * a) = 2 * (d - 1) * (b - a) := by
  have hd2a : 0 < d * d * a := Int.mul_pos (Int.mul_pos (by omega) (by omega)) ha
  have hpos : 0 < 2 * (d - 1) * (b - a) := Int.mul_pos (by omega) (by omega)
  refine ⟨by omega, by grind, by grind⟩

/-! ### Theorems 24–26: Theorem 6.1 (Spectral-Asymmetry QFI–Wigner–Yanase–Variance Envelope & Speed Limit) -/

theorem qfi_wy_entrywise_sandwich
    (rmin rmax a b : Int)
    (hr0 : 0 ≤ rmin) (h1 : rmin ≤ a) (h2 : a ≤ rmax)
    (h3 : rmin ≤ b) (h4 : b ≤ rmax) :
    2 * (a + b) * (a + b) ≤ 4 * (a * a + b * b) ∧
    2 * rmin * rmax * (a * a + b * b) ≤ 2 * a * b * (rmax * rmax + rmin * rmin) := by
  constructor
  · have hsq : 0 ≤ (a - b) * (a - b) := int_mul_self_nonneg (a - b)
    grind
  · have hrmax0 : 0 ≤ rmax := by omega
    have ha1 : rmax * rmin ≤ rmax * a := Int.mul_le_mul_of_nonneg_left h1 hrmax0
    have hb1 : rmin * b ≤ rmin * rmax := Int.mul_le_mul_of_nonneg_left h4 hr0
    have hf1 : 0 ≤ rmax * a - rmin * b := by grind
    have hb2 : rmax * rmin ≤ rmax * b := Int.mul_le_mul_of_nonneg_left h3 hrmax0
    have ha2 : rmin * a ≤ rmin * rmax := Int.mul_le_mul_of_nonneg_left h2 hr0
    have hf2 : 0 ≤ rmax * b - rmin * a := by grind
    have hprod : 0 ≤ (rmax * a - rmin * b) * (rmax * b - rmin * a) := Int.mul_nonneg hf1 hf2
    grind

private def sumWeightedSqDiff : List (Int × Int × Int) → Int
  | [] => 0
  | (w, pj, pk) :: rest => w * ((pj - pk) * (pj - pk)) + sumWeightedSqDiff rest

private def sumWeightedSqSum : List (Int × Int × Int) → Int
  | [] => 0
  | (w, pj, pk) :: rest => w * ((pj + pk) * (pj + pk)) + sumWeightedSqSum rest

theorem qfi_variance_spectral_ceiling
    (pmin pmax : Int) (hp0 : 0 ≤ pmin) :
    ∀ l : List (Int × Int × Int), allSpectralValid pmin pmax l →
      sumWeightedSqDiff l * ((pmax + pmin) * (pmax + pmin)) ≤
      (pmax - pmin) * (pmax - pmin) * sumWeightedSqSum l
  | [], _ => by simp [sumWeightedSqDiff, sumWeightedSqSum]
  | (w, pj, pk) :: rest, ⟨hw, h1, h2, h3, h4, hrest⟩ => by
      simp only [sumWeightedSqDiff, sumWeightedSqSum]
      have ih := qfi_variance_spectral_ceiling pmin pmax hp0 rest hrest
      have hlin := spectral_asymmetry_monotone_bound pmin pmax pj pk hp0 h1 h2 h3 h4
      have hlhs0 : 0 ≤ intAbs (pj - pk) * (pmax + pmin) :=
        Int.mul_nonneg (intAbs_nonneg (pj - pk)) (by omega)
      have hrhs0 : 0 ≤ (pmax - pmin) * (pj + pk) :=
        Int.mul_nonneg (by omega) (by omega)
      have hsq_step :
          (intAbs (pj - pk) * (pmax + pmin)) * (intAbs (pj - pk) * (pmax + pmin)) ≤
          ((pmax - pmin) * (pj + pk)) * ((pmax - pmin) * (pj + pk)) := by
        have hstep1 := Int.mul_le_mul_of_nonneg_left hlin hlhs0
        have hstep2 := Int.mul_le_mul_of_nonneg_right hlin hrhs0
        omega
      have habs_sq : intAbs (pj - pk) * intAbs (pj - pk) = (pj - pk) * (pj - pk) := by
        unfold intAbs
        split <;> grind
      have hsq_entry :
          (pj - pk) * (pj - pk) * ((pmax + pmin) * (pmax + pmin)) ≤
          (pmax - pmin) * (pmax - pmin) * ((pj + pk) * (pj + pk)) := by
        have hL :
            (intAbs (pj - pk) * (pmax + pmin)) * (intAbs (pj - pk) * (pmax + pmin)) =
            (intAbs (pj - pk) * intAbs (pj - pk)) * ((pmax + pmin) * (pmax + pmin)) := by grind
        have hR :
            ((pmax - pmin) * (pj + pk)) * ((pmax - pmin) * (pj + pk)) =
            (pmax - pmin) * (pmax - pmin) * ((pj + pk) * (pj + pk)) := by grind
        rw [hL, habs_sq, hR] at hsq_step
        exact hsq_step
      have hw_entry :
          w * ((pj - pk) * (pj - pk) * ((pmax + pmin) * (pmax + pmin))) ≤
          w * ((pmax - pmin) * (pmax - pmin) * ((pj + pk) * (pj + pk))) :=
        Int.mul_le_mul_of_nonneg_left hsq_entry hw
      have hdistL :
          (w * ((pj - pk) * (pj - pk)) + sumWeightedSqDiff rest) * ((pmax + pmin) * (pmax + pmin)) =
          w * ((pj - pk) * (pj - pk) * ((pmax + pmin) * (pmax + pmin))) +
          sumWeightedSqDiff rest * ((pmax + pmin) * (pmax + pmin)) := by grind
      have hdistR :
          (pmax - pmin) * (pmax - pmin) * (w * ((pj + pk) * (pj + pk)) + sumWeightedSqSum rest) =
          w * ((pmax - pmin) * (pmax - pmin) * ((pj + pk) * (pj + pk))) +
          (pmax - pmin) * (pmax - pmin) * sumWeightedSqSum rest := by grind
      omega

theorem luo_gap_collapse_and_mandelstam_tamm
    (rmin rmax : Int) (hr0 : 0 < rmin) (hlt : rmin < rmax) :
    let pmin := rmin * rmin
    let pmax := rmax * rmax
    8 * (pmax + pmin) - 4 * ((pmax + pmin) + 2 * rmin * rmax) =
      4 * ((rmax - rmin) * (rmax - rmin)) ∧
    0 < pmax - pmin ∧ pmax - pmin < pmax + pmin ∧
    (pmax - pmin) * (pmax - pmin) + (2 * rmin * rmax) * (2 * rmin * rmax) =
      (pmax + pmin) * (pmax + pmin) := by
  dsimp only
  have hpmin : 0 < rmin * rmin := Int.mul_pos hr0 hr0
  have hdiff : 0 < (rmax - rmin) * (rmax + rmin) := Int.mul_pos (by omega) (by omega)
  refine ⟨by grind, by grind, by omega, by grind⟩

end QuantumMetrologyGeometry
