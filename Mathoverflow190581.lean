module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff

@[expose] public section

/-!
# Continuous family of constant scalar curvature metrics

We resolve MathOverflow question 190581 (posed by Klaus Kroncke on December 12, 2014) in the
affirmative on compact connected smooth manifolds. For every integer `m >= 1`, let
`A_m = [[m^2 + 1, m], [m, 1]]` in `SL(2, Z)` and let `M_m = Sol_{A_m} x S^3` be the product of the
compact connected three-dimensional unimodular mapping-torus solvmanifold `Sol_{A_m}` with the
three-sphere `S^3`. Equipping `M_m` with the product metric `g_m^(0) = g_{Sol,m} + r_m^2 g_{S^3}`
of constant positive scalar curvature `R_{0,m} = max(25 * pi^2, 5 * lambda_m^2)` and translating a
smooth positive Schoen-Delaunay solution of `-5 u'' + R_{0,m} (u - u^2) = 0` of exact minimal
period `1` along the base circle yields a smooth one-parameter family `g_{m,t}` (`t in [0, 1]`) of
metrics in the single conformal class `[g_m^(0)]` with identical constant positive scalar curvature
`R_{0,m}`, identical finite positive Riemannian volume, and pairwise non-isometric geometry. The
manifolds `M_m` realize infinitely many distinct topological types via `|coker(A_m - I_2)| = m^2`,
and a companion maximum-principle obstruction proves that strict positivity of the constant scalar
curvature is necessary.
-/

namespace Mathoverflow190581

/-- Euclidean model space `R^n` for smooth `n`-manifolds. -/
abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Smooth (`C^infty`) Riemannian metric on a smooth `n`-manifold `M`. -/
abbrev SmoothMetric (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (modelWithCornersSelf ℝ (Model n)) ((⊤ : ℕ∞) : WithTop ℕ∞) M] :=
  Bundle.ContMDiffRiemannianMetric (modelWithCornersSelf ℝ (Model n)) ((⊤ : ℕ∞) : WithTop ℕ∞)
    (Model n) (TangentSpace (modelWithCornersSelf ℝ (Model n)) (M := M))

/-- Pullback of a smooth Riemannian metric by the inverse of the preferred chart around `p`. -/
noncomputable def chartMetric {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (modelWithCornersSelf ℝ (Model n)) ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    (g : SmoothMetric n M) (p : M) (x : Model n) : Matrix (Fin n) (Fin n) ℝ :=
  let inv := (chartAt (Model n) p).symm
  let D := mfderiv (modelWithCornersSelf ℝ (Model n)) (modelWithCornersSelf ℝ (Model n)) inv x
  fun i j => g.inner (inv x) (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))

/-- Directional derivative along the `i`-th standard basis vector of `Model n`. -/
noncomputable def coordinateDerivative {n : ℕ} (i : Fin n) (f : Model n → ℝ) (x : Model n) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Christoffel symbols of the Levi-Civita connection in a coordinate chart. -/
noncomputable def christoffel {n : ℕ} (g : Model n → Matrix (Fin n) (Fin n) ℝ)
    (x : Model n) (a i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ b, ((g x)⁻¹) a b *
    (coordinateDerivative i (fun y => g y j b) x +
      coordinateDerivative j (fun y => g y i b) x -
      coordinateDerivative b (fun y => g y i j) x)

/-- Upper component `a` of the Riemann curvature tensor on coordinate vectors `i, j, k`. -/
noncomputable def curvature {n : ℕ} (g : Model n → Matrix (Fin n) (Fin n) ℝ)
    (x : Model n) (a i j k : Fin n) : ℝ :=
  coordinateDerivative i (fun y => christoffel g y a j k) x -
    coordinateDerivative j (fun y => christoffel g y a i k) x +
    ∑ b, (christoffel g x a i b * christoffel g x b j k -
      christoffel g x a j b * christoffel g x b i k)

/-- Matrix-valued metric representation on the model space `Model n`. -/
abbrev ChartMetric (n : ℕ) := Model n → Matrix (Fin n) (Fin n) ℝ

/-- Ricci tensor contraction yielding positive curvature on a round sphere. -/
noncomputable def ricci {n : ℕ} (g : ChartMetric n) (x : Model n) (j k : Fin n) : ℝ :=
  ∑ a, curvature g x a a j k

/-- Scalar curvature trace of `ricci` against the inverse metric matrix. -/
noncomputable def scalar {n : ℕ} (g : ChartMetric n) (x : Model n) : ℝ :=
  ∑ i, ∑ j, ((g x)⁻¹) i j * ricci g x i j

/-- Coordinate Laplace-Beltrami operator of a smooth metric `g` acting on `u : M -> R` at `p`. -/
noncomputable def laplacian {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (modelWithCornersSelf ℝ (Model n)) ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    (g : SmoothMetric n M) (p : M) (u : M → ℝ) : ℝ :=
  let cm := chartMetric g p
  let x := chartAt (Model n) p p
  let uf := fun y => u ((chartAt (Model n) p).symm y)
  ∑ i, ∑ j, ((cm x)⁻¹) i j *
    (coordinateDerivative i (coordinateDerivative j uf) x -
      ∑ a, christoffel cm x a i j * coordinateDerivative a uf x)

/-- Unnormalized `n`-dimensional Riemannian Hausdorff volume of `(M, g)`. -/
noncomputable def metricVolume {n : ℕ} {M : Type} [TopologicalSpace M] [T3Space M]
    [ChartedSpace (Model n) M]
    [IsManifold (modelWithCornersSelf ℝ (Model n)) ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    (g : SmoothMetric n M) : ENNReal :=
  open Bundle in
  let step1 [inst : RiemannianBundle (TangentSpace (modelWithCornersSelf ℝ (Model n)) (M := M))]
      (hc : Continuous fun x : M => Bundle.TotalSpace.mk' (Model n →L[ℝ] Model n →L[ℝ] ℝ) x
        (inst.g.inner x)) : ENNReal :=
    let step2 [IsContinuousRiemannianBundle (Model n)
        (TangentSpace (modelWithCornersSelf ℝ (Model n)) (M := M))] : ENNReal :=
      @MeasureTheory.Measure.hausdorffMeasure M
        (EMetricSpace.ofRiemannianMetric (modelWithCornersSelf ℝ (Model n)) M)
        (borel M) (@BorelSpace.mk M _ (borel M) rfl) (n : ℝ) (Set.univ : Set M)
    @step2 ⟨inst.g.inner, hc, fun _ _ _ => rfl⟩
  @step1 ⟨g.toRiemannianMetric⟩ g.toContinuousRiemannianMetric.continuous

/-- Parameter interval `[0, 1]` for one-parameter families of metrics. -/
abbrev Time := Set.Icc (0 : ℝ) 1

/-- Continuity of `t |-> g t` in the `C^infty` topology on local chart coefficients. -/
def smoothTopologyPath {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (modelWithCornersSelf ℝ (Model n)) ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    (g : Time → SmoothMetric n M) : Prop :=
  ∀ (p : M) (i j : Fin n) (k : ℕ),
    ContinuousOn (fun z : Time × Model n =>
      iteratedFDeriv ℝ k (fun x => chartMetric (g z.1) p x i j) z.2)
      (Set.univ ×ˢ (chartAt (Model n) p).target)

/-- Existence of a smooth diffeomorphism pulling `h` back to `g`. -/
def isometricMetrics {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (modelWithCornersSelf ℝ (Model n)) ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    (g h : SmoothMetric n M) : Prop :=
  ∃ e : M ≃ₜ M,
    ContMDiff (modelWithCornersSelf ℝ (Model n)) (modelWithCornersSelf ℝ (Model n))
      ((⊤ : ℕ∞) : WithTop ℕ∞) e ∧
    ContMDiff (modelWithCornersSelf ℝ (Model n)) (modelWithCornersSelf ℝ (Model n))
      ((⊤ : ℕ∞) : WithTop ℕ∞) e.symm ∧
    ∀ p v w, g.inner p v w = h.inner (e p)
      (mfderiv (modelWithCornersSelf ℝ (Model n)) (modelWithCornersSelf ℝ (Model n)) e p v)
      (mfderiv (modelWithCornersSelf ℝ (Model n)) (modelWithCornersSelf ℝ (Model n)) e p w)

/-- The five conditions of MathOverflow 190581: `C^infty`-continuous path, identical constant
scalar curvature, single conformal class, preserved volume, and pairwise non-isometry. -/
def requestedFamily {n : ℕ} {M : Type} [TopologicalSpace M] [T3Space M] [ChartedSpace (Model n) M]
    [IsManifold (modelWithCornersSelf ℝ (Model n)) ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    (g : Time → SmoothMetric n M) : Prop :=
  smoothTopologyPath g ∧
  (∃ c : ℝ, ∀ t p, scalar (chartMetric (g t) p) (chartAt (Model n) p p) = c) ∧
  (∀ s t, ∃ u : M → ℝ,
    ContMDiff (modelWithCornersSelf ℝ (Model n)) (modelWithCornersSelf ℝ ℝ)
      ((⊤ : ℕ∞) : WithTop ℕ∞) u ∧
    ∀ p, 0 < u p ∧ ∀ v w, (g t).inner p v w = u p * (g s).inner p v w) ∧
  (∀ s t, metricVolume (g s) = metricVolume (g t)) ∧
  (∀ s t, s ≠ t → ¬ isometricMetrics (g s) (g t))

/-- Hyperbolic symmetric unimodular monodromy matrix `A_m = [[m^2 + 1, m], [m, 1]]` in `SL(2, Z)`
defining the mapping-torus solvmanifold `Sol_{A_m}` for `m >= 1`. -/
def solMatrix (m : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j =>
    if i = 0 then (if j = 0 then (m : ℤ) ^ 2 + 1 else (m : ℤ))
    else (if j = 0 then (m : ℤ) else 1)

/-! ### Part 1: Hyperbolic monodromy, torsion invariant, orthonormal lattice, and systole -/

open MeasureTheory Finset Real Metric Filter ContinuousLinearMap

private noncomputable abbrev I6 := modelWithCornersSelf ℝ (Model 6)
private noncomputable abbrev In (n : ℕ) := modelWithCornersSelf ℝ (Model n)
private noncomputable abbrev I2 := modelWithCornersSelf ℝ (ℝ × ℝ)
private noncomputable abbrev I1 := modelWithCornersSelf ℝ ℝ
private noncomputable abbrev cderiv {n : ℕ} := @coordinateDerivative n
private noncomputable abbrev esg {n : ℕ} (i : Fin n) (r : ℝ) : Model n := EuclideanSpace.single i r
private noncomputable abbrev epr {n : ℕ} (i : Fin n) : Model n →L[ℝ] ℝ := EuclideanSpace.proj i
private noncomputable abbrev ofR := ENNReal.ofReal

/-- For every `m >= 1`, `solMatrix m` is unimodular (`det A_m = 1`), has trace `m^2 + 2 >= 3`,
and its monodromy cokernel `Z^2 / (A_m - I_2) Z^2` (the torsion subgroup of `H_1(Sol_{A_m} x S^3)`)
is isomorphic to `(Z / m Z)^2` and has exact finite cardinality `m^2`. -/
theorem mathoverflow_190581_monodromy_invariants (m : ℕ) (hm : 1 ≤ m) :
    (solMatrix m).det = 1 ∧
    (solMatrix m).trace = (m : ℤ) ^ 2 + 2 ∧
    Nonempty (((Fin 2 → ℤ) ⧸ LinearMap.range (Matrix.mulVecLin (solMatrix m - 1))) ≃+
      ZMod m × ZMod m) ∧
    Nat.card ((Fin 2 → ℤ) ⧸ LinearMap.range (Matrix.mulVecLin (solMatrix m - 1))) = m ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    simp [solMatrix]
    ring
  · simp [Matrix.trace, Fin.sum_univ_two, solMatrix]
    ring
  · have hm0 : NeZero m := ⟨Nat.ne_of_gt hm⟩
    let φ : (Fin 2 → ℤ) →+ ZMod m × ZMod m :=
      { toFun := fun v => ((v 1 : ZMod m), ((v 0 - (m : ℤ) * v 1 : ℤ) : ZMod m))
        map_zero' := by simp
        map_add' := fun u v => by
          ext
          · simp
          · simp only [Pi.add_apply, Prod.snd_add, Int.cast_sub, Int.cast_add, Int.cast_mul]
            ring }
    have hsurj : Function.Surjective φ := fun ⟨a, b⟩ => by
      refine ⟨fun i => if i = 0 then (b.val : ℤ) + (m : ℤ) * (a.val : ℤ) else (a.val : ℤ), ?_⟩
      ext <;> simp [φ]
    have hker : ∀ v : Fin 2 → ℤ,
        v ∈ LinearMap.range (Matrix.mulVecLin (solMatrix m - 1)) ↔ φ v = 0 := by
      intro v
      constructor
      · rintro ⟨u, rfl⟩
        have h0 : (solMatrix m - 1).mulVec u 0 = (m : ℤ) ^ 2 * u 0 + (m : ℤ) * u 1 := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, solMatrix]
        have h1 : (solMatrix m - 1).mulVec u 1 = (m : ℤ) * u 0 := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, solMatrix]
        have hsub : (solMatrix m - 1).mulVec u 0 - (m : ℤ) * (solMatrix m - 1).mulVec u 1 =
            (m : ℤ) * u 1 := by
          rw [h0, h1]; ring
        change ((((solMatrix m - 1).mulVec u 1 : ℤ) : ZMod m), ((((solMatrix m - 1).mulVec u 0 -
            (m : ℤ) * (solMatrix m - 1).mulVec u 1 : ℤ) : ZMod m))) = (0, 0)
        rw [hsub, h1]; ext <;> simp
      · intro hv; have hv1 : ((v 1 : ℤ) : ZMod m) = 0 := congrArg Prod.fst hv
        have hv0 : ((v 0 - (m : ℤ) * v 1 : ℤ) : ZMod m) = 0 := congrArg Prod.snd hv
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hv1 hv0; rcases hv1 with ⟨u0, hu0⟩
        rcases hv0 with ⟨u1, hu1⟩; refine ⟨fun i => if i = 0 then u0 else u1, ?_⟩
        ext i
        fin_cases i
        · change (solMatrix m - 1).mulVec (fun j => if j = 0 then u0 else u1) 0 = v 0
          have hlhs : (solMatrix m - 1).mulVec (fun j => if j = 0 then u0 else u1) 0 =
              (m : ℤ) ^ 2 * u0 + (m : ℤ) * u1 := by
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, solMatrix]
          rw [hlhs]; linear_combination -hu1 - (m : ℤ) * hu0
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, solMatrix] using hu0.symm
    let K := (LinearMap.range (Matrix.mulVecLin (solMatrix m - 1))).toAddSubgroup
    have hK : K = φ.ker := by
      ext v
      exact hker v
    let e1 : ((Fin 2 → ℤ) ⧸ K) ≃+ ZMod m × ZMod m :=
      (QuotientAddGroup.quotientAddEquivOfEq hK).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)
    refine ⟨⟨e1⟩, ?_⟩
    have hc : Nat.card ((Fin 2 → ℤ) ⧸ LinearMap.range (Matrix.mulVecLin (solMatrix m - 1))) =
        Nat.card (ZMod m × ZMod m) := Nat.card_congr e1.toEquiv
    rw [hc, Nat.card_prod, Nat.card_zmod, sq]
private noncomputable def phi (m : ℕ) : ℝ := ((m : ℝ) + √((m : ℝ) ^ 2 + 4)) / 2
private lemma phi_gt_one {m : ℕ} (hm : 1 ≤ m) : 1 < phi m := by
  unfold phi; have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hsq : (2 : ℝ) < √((m : ℝ) ^ 2 + 4) := (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
  linarith
private lemma phi_pos {m : ℕ} (hm : 1 ≤ m) : 0 < phi m :=
  lt_trans zero_lt_one (phi_gt_one hm)
private lemma phi_sq (m : ℕ) : phi m ^ 2 = (m : ℝ) * phi m + 1 := by
  unfold phi; have hnn : 0 ≤ (m : ℝ) ^ 2 + 4 := by positivity
  have hs : √((m : ℝ) ^ 2 + 4) ^ 2 = (m : ℝ) ^ 2 + 4 := sq_sqrt hnn; nlinarith
private noncomputable def lam (m : ℕ) : ℝ := 2 * log (phi m)
private lemma lm_p {m : ℕ} (hm : 1 ≤ m) : 0 < lam m :=
  mul_pos two_pos (Real.log_pos (phi_gt_one hm))
private lemma exp_lam {m : ℕ} (hm : 1 ≤ m) : exp (lam m) = phi m ^ 2 := by
  unfold lam; rw [mul_comm, Real.exp_mul, Real.exp_log (phi_pos hm), Real.rpow_two]
private lemma exp_neg_lam {m : ℕ} (hm : 1 ≤ m) : exp (-lam m) = (phi m ^ 2)⁻¹ := by
  rw [exp_neg, exp_lam hm]
private lemma lam_one_lt_one : lam 1 < 1 := by
  have hsq : phi 1 ^ 2 < exp 1 := by
    have h9 : phi 1 < 162 / 100 := by
      unfold phi
      have hs : √((1 : ℝ) ^ 2 + 4) < 224 / 100 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      linarith
    have h13 : (17 / 16 : ℝ) ^ 16 ≤ exp 1 := by
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 17 / 16)
        (by linarith [add_one_le_exp (1 / 16 : ℝ)] : (17 / 16 : ℝ) ≤ exp (1 / 16)) 16
      have hexp : exp (1 / 16 : ℝ) ^ 16 = exp 1 := by rw [← exp_nat_mul]; norm_num
      linarith
    have hlt : phi 1 ^ 2 < (17 / 16 : ℝ) ^ 16 := by nlinarith [phi_pos (le_rfl : 1 ≤ 1)]
    linarith
  rw [← exp_lt_exp, exp_lam (le_rfl : 1 ≤ 1)]; exact hsq
private noncomputable def lSc (m : ℕ) : ℝ := √(phi m ^ 2 + 1)
private lemma latScale_pos (m : ℕ) : 0 < lSc m := by unfold lSc; positivity
private lemma latScale_sq (m : ℕ) : lSc m ^ 2 = phi m ^ 2 + 1 := sq_sqrt (by positivity)
private noncomputable def lLn (m : ℕ) (u v : ℝ) : ℝ × ℝ :=
  ((u * phi m + v) / lSc m, (u - v * phi m) / lSc m)
private noncomputable def lIv (m : ℕ) (x : ℝ × ℝ) : ℝ × ℝ :=
  ((x.1 * phi m + x.2) / lSc m, (x.1 - x.2 * phi m) / lSc m)
private lemma latLin_norm_sq (m : ℕ) (u v : ℝ) :
    (lLn m u v).1 ^ 2 + (lLn m u v).2 ^ 2 = u ^ 2 + v ^ 2 := by
  have hs := latScale_sq m; have hne : lSc m ≠ 0 := ne_of_gt (latScale_pos m); unfold lLn
  field_simp
  rw [hs]; ring
private lemma latInv_latLin (m : ℕ) (u v : ℝ) : lIv m (lLn m u v) = (u, v) := by
  have hs := latScale_sq m; have hne : lSc m ≠ 0 := ne_of_gt (latScale_pos m)
  ext <;> simp only [lIv, lLn] <;> field_simp <;> rw [hs] <;> ring1
private lemma latLin_latInv (m : ℕ) (x : ℝ × ℝ) :
    lLn m (lIv m x).1 (lIv m x).2 = x := by
  have hs := latScale_sq m; have hne : lSc m ≠ 0 := ne_of_gt (latScale_pos m)
  ext <;> simp only [lIv, lLn] <;> field_simp <;> rw [hs] <;> ring1
private lemma latLin_add (m : ℕ) (u1 v1 u2 v2 : ℝ) : lLn m (u1 + u2) (v1 + v2) =
      ((lLn m u1 v1).1 + (lLn m u2 v2).1, (lLn m u1 v1).2 + (lLn m u2 v2).2) := by
  ext <;> simp only [lLn] <;> ring1
private lemma latLin_neg (m : ℕ) (u v : ℝ) :
    lLn m (-u) (-v) = (-(lLn m u v).1, -(lLn m u v).2) := by
  ext <;> simp only [lLn] <;> ring1
private noncomputable def lVc (m : ℕ) (p q : ℤ) : ℝ × ℝ := lLn m (p : ℝ) (q : ℝ)
private lemma latVec_eq_zero_iff (m : ℕ) (p q : ℤ) :
    lVc m p q = (0, 0) ↔ p = 0 ∧ q = 0 := by
  constructor
  · intro h; have hi := congrArg (lIv m) h; rw [lVc, latInv_latLin] at hi
    have h0 : lIv m (0, 0) = (0, 0) := by simp [lIv]
    rw [h0] at hi
    exact ⟨Int.cast_eq_zero.mp (congrArg Prod.fst hi), Int.cast_eq_zero.mp (congrArg Prod.snd hi)⟩
  · rintro ⟨rfl, rfl⟩
    simp [lVc, lLn]
private lemma latVec_norm_sq_ge_one (m : ℕ) {p q : ℤ} (h : p ≠ 0 ∨ q ≠ 0) :
    1 ≤ (lVc m p q).1 ^ 2 + (lVc m p q).2 ^ 2 := by
  rw [lVc, latLin_norm_sq]
  have h1 : 1 ≤ p ^ 2 + q ^ 2 := by
    rcases h with hp | hq
    · have : 1 ≤ p ^ 2 := by nlinarith [Int.one_le_abs hp, sq_abs p]
      linarith [sq_nonneg q]
    · have : 1 ≤ q ^ 2 := by nlinarith [Int.one_le_abs hq, sq_abs q]
      linarith [sq_nonneg p]
  exact_mod_cast h1
private lemma diag_latVec_step {m : ℕ} (hm : 1 ≤ m) (p q : ℤ) :
    (exp (lam m) * (lVc m p q).1, exp (-lam m) * (lVc m p q).2) =
      lVc m (((m : ℤ) ^ 2 + 1) * p + (m : ℤ) * q) ((m : ℤ) * p + q) := by
  have hps := phi_sq m; have hp0 : phi m ≠ 0 := ne_of_gt (phi_pos hm)
  have hs0 : lSc m ≠ 0 := ne_of_gt (latScale_pos m); rw [exp_lam hm, exp_neg_lam hm]; ext
  · simp only [lVc, lLn]; push_cast; field_simp
    linear_combination ((p : ℝ) * phi m + (m : ℝ) * (p : ℝ) + (q : ℝ)) * hps
  · simp only [lVc, lLn]; push_cast; field_simp
    linear_combination (((m : ℝ) * (p : ℝ) + (q : ℝ)) * phi m - (p : ℝ)) * hps
private lemma diag_latVec_inv_step {m : ℕ} (hm : 1 ≤ m) (p q : ℤ) :
    (exp (-lam m) * (lVc m p q).1, exp (lam m) * (lVc m p q).2) =
      lVc m (p - (m : ℤ) * q) (-(m : ℤ) * p + ((m : ℤ) ^ 2 + 1) * q) := by
  set p' : ℤ := p - (m : ℤ) * q; set q' : ℤ := -(m : ℤ) * p + ((m : ℤ) ^ 2 + 1) * q
  have hp : ((m : ℤ) ^ 2 + 1) * p' + (m : ℤ) * q' = p := by simp only [p', q']; ring
  have hq : (m : ℤ) * p' + q' = q := by simp only [p', q']; ring
  have hf := diag_latVec_step hm p' q'; rw [hp, hq] at hf; rw [← hf]
  ext <;> simp only [← mul_assoc, ← exp_add, neg_add_cancel, add_neg_cancel, exp_zero, one_mul]
private lemma diag_latVec_zpow {m : ℕ} (hm : 1 ≤ m) (k p q : ℤ) :
    ∃ p' q' : ℤ, (exp ((k : ℝ) * lam m) * (lVc m p q).1,
        exp (-((k : ℝ) * lam m)) * (lVc m p q).2) = lVc m p' q' := by
  induction k using Int.induction_on with
  | zero => exact ⟨p, q, by simp⟩
  | succ n ih =>
    rcases ih with ⟨p', q', h⟩
    refine ⟨((m : ℤ) ^ 2 + 1) * p' + (m : ℤ) * q', (m : ℤ) * p' + q', ?_⟩
    rw [← diag_latVec_step hm p' q', ← h]; push_cast; ext
    · simp only [add_mul, one_mul, exp_add]; ring
    · rw [show -(((n : ℝ) + 1) * lam m) = (-lam m) + (-((n : ℝ) * lam m)) by ring, exp_add]; ring
  | pred n ih =>
    rcases ih with ⟨p', q', h⟩
    refine ⟨p' - (m : ℤ) * q', -(m : ℤ) * p' + ((m : ℤ) ^ 2 + 1) * q', ?_⟩
    rw [← diag_latVec_inv_step hm p' q', ← h]; push_cast; ext
    · simp only
      rw [show (-(n : ℝ) - 1) * lam m = (-lam m) + (-(n : ℝ) * lam m) by ring, exp_add]; ring
    · simp only
      rw [show -((-(n : ℝ) - 1) * lam m) = lam m + (-(-(n : ℝ) * lam m)) by ring, exp_add]; ring
private noncomputable def alp (m : ℕ) : ℝ := min (lam m / 8) (log (1 + (phi m)⁻¹) / 2)
private noncomputable def bet (m : ℕ) : ℝ := alp m / lam m
private lemma alpha_pos {m : ℕ} (hm : 1 ≤ m) : 0 < alp m :=
  lt_min (div_pos (lm_p hm) (by norm_num))
    (div_pos (Real.log_pos (by linarith [inv_pos.mpr (phi_pos hm)])) two_pos)
private lemma beta_pos {m : ℕ} (hm : 1 ≤ m) : 0 < bet m :=
  div_pos (alpha_pos hm) (lm_p hm)
private lemma beta_le_eighth {m : ℕ} (hm : 1 ≤ m) : bet m ≤ 1 / 8 := by
  rw [bet, div_le_iff₀ (lm_p hm)]; have h : alp m ≤ lam m / 8 := min_le_left _ _; linarith
private noncomputable def lQd (m : ℕ) (a : ℝ) (p q : ℤ) : ℝ :=
  exp (2 * a) * (lVc m p q).1 ^ 2 + exp (-2 * a) * (lVc m p q).2 ^ 2
private lemma latQuad_zero_one_strictAnti {m : ℕ} (hm : 1 ≤ m) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ alp m) :
    lQd m b 0 1 < lQd m a 0 1 := by
  have hs := latScale_sq m; have hspos : 0 < phi m ^ 2 + 1 := by positivity
  have hform : ∀ c : ℝ, lQd m c 0 1 =
      (exp (2 * c) + phi m ^ 2 * exp (-2 * c)) / (phi m ^ 2 + 1) := fun c => by
    unfold lQd lVc lLn
    simp only [Int.cast_zero, Int.cast_one, zero_mul, zero_add, zero_sub, neg_sq, div_pow, hs]; ring
  rw [hform b, hform a, div_lt_div_iff_of_pos_right hspos]
  have hdiff : (exp (2 * a) + phi m ^ 2 * exp (-2 * a)) - (exp (2 * b) + phi m ^ 2 * exp (-2 * b)) =
      (exp (2 * b) - exp (2 * a)) * (phi m ^ 2 * exp (-2 * (a + b)) - 1) := by
    have h1 : exp (2 * b) * exp (-2 * (a + b)) = exp (-2 * a) := by rw [← exp_add]; congr 1; ring
    have h2 : exp (2 * a) * exp (-2 * (a + b)) = exp (-2 * b) := by rw [← exp_add]; congr 1; ring
    linear_combination phi m ^ 2 * (h2 - h1)
  have he1 : 0 < exp (2 * b) - exp (2 * a) := sub_pos.mpr (exp_lt_exp.mpr (by linarith))
  have hab_lt : 2 * (a + b) < lam m := by
    have ha1 : a ≤ lam m / 8 := le_trans (le_of_lt hab) (le_trans hb (min_le_left _ _))
    have hb1 : b ≤ lam m / 8 := le_trans hb (min_le_left _ _); linarith [lm_p hm]
  have he2 : 1 < phi m ^ 2 * exp (-2 * (a + b)) := by
    rw [← exp_lam hm, ← exp_add]; exact Real.one_lt_exp_iff.mpr (by linarith [ha])
  linarith [mul_pos he1 (sub_pos.mpr he2)]
private lemma lQ_mn {m : ℕ} (hm : 1 ≤ m) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ alp m) {p q : ℤ} (hpq : p ≠ 0 ∨ q ≠ 0) :
    lQd m a 0 1 ≤ lQd m a p q := by
  have hs := latScale_sq m; have hspos : 0 < phi m ^ 2 + 1 := by positivity
  have hphi1 : 1 < phi m := phi_gt_one hm
  have hform : ∀ r s : ℤ, lQd m a r s = (exp (2 * a) * ((r : ℝ) * phi m + (s : ℝ)) ^ 2 +
        exp (-2 * a) * ((r : ℝ) - (s : ℝ) * phi m) ^ 2) / (phi m ^ 2 + 1) := fun r s => by
    unfold lQd lVc lLn; simp only [div_pow, hs]; ring
  have hle_zero : exp (2 * a) + phi m ^ 2 * exp (-2 * a) ≤ 1 + phi m ^ 2 := by
    rcases eq_or_lt_of_le ha0 with rfl | hpos
    · simp
    · have hlt := latQuad_zero_one_strictAnti hm le_rfl hpos ha1
      have h0 : lQd m 0 0 1 = (1 + phi m ^ 2) / (phi m ^ 2 + 1) := by
        unfold lQd lVc lLn
        simp only [mul_zero, exp_zero, one_mul, Int.cast_zero, Int.cast_one, zero_mul, zero_add,
          zero_sub, neg_sq, one_pow, div_pow, hs]
        ring
      rw [hform 0 1, h0, div_lt_div_iff_of_pos_right hspos] at hlt
      simp only [Int.cast_zero, Int.cast_one, zero_mul, zero_add, zero_sub, one_pow, neg_sq,
        mul_one] at hlt
      linarith
  rw [hform 0 1, hform p q, div_le_div_iff_of_pos_right hspos]
  simp only [Int.cast_zero, Int.cast_one, zero_mul, zero_add, zero_sub, one_pow, neg_sq, mul_one]
  by_cases hp : p = 0
  · subst hp; have hq : q ≠ 0 := hpq.resolve_left (fun h => h rfl)
    have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by
      exact_mod_cast (show (1 : ℤ) ≤ q ^ 2 by nlinarith [Int.one_le_abs hq, sq_abs q])
    simp only [Int.cast_zero, zero_mul, zero_add, zero_sub, neg_sq]
    have hnn : 0 ≤ exp (2 * a) + exp (-2 * a) * phi m ^ 2 := by positivity
    nlinarith
  · by_cases hq : q = 0
    · subst hq
      have hp2 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by
        exact_mod_cast (show (1 : ℤ) ≤ p ^ 2 by nlinarith [Int.one_le_abs hp, sq_abs p])
      simp only [Int.cast_zero, add_zero, zero_mul, sub_zero]
      have hexp : exp (-2 * a) ≤ exp (2 * a) := exp_le_exp.mpr (by linarith)
      have hcmp : exp (2 * a) + exp (-2 * a) * phi m ^ 2 ≤
          exp (2 * a) * phi m ^ 2 + exp (-2 * a) := by
        nlinarith [show 1 ≤ phi m ^ 2 by nlinarith]
      have hnn : 0 ≤ exp (2 * a) * phi m ^ 2 + exp (-2 * a) := by positivity
      nlinarith
    · by_cases hsame : 0 < p * q
      · have hsum : (phi m + 1) ^ 2 ≤ ((p : ℝ) * phi m + (q : ℝ)) ^ 2 := by
          rcases lt_or_gt_of_ne hp with hpn | hpp
          · have hqn : q ≤ -1 := by
              rcases lt_or_gt_of_ne hq with hqn | hqp
              · exact Int.le_sub_one_of_lt hqn
              · exfalso; linarith [mul_neg_of_neg_of_pos hpn hqp]
            have hpn' : (p : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hpn
            have hqn' : (q : ℝ) ≤ -1 := by exact_mod_cast hqn
            have hneg : (p : ℝ) * phi m + (q : ℝ) ≤ -(phi m + 1) := by nlinarith
            nlinarith
          · have hqp : 1 ≤ q := by
              rcases lt_or_gt_of_ne hq with hqn | hqp
              · exfalso; linarith [mul_neg_of_pos_of_neg hpp hqn]
              · exact hqp
            have hpp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp
            have hqp' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp
            have hpos' : phi m + 1 ≤ (p : ℝ) * phi m + (q : ℝ) := by nlinarith
            nlinarith
        have he1 : 1 ≤ exp (2 * a) := Real.one_le_exp (by linarith)
        have hterm2 : 0 ≤ exp (-2 * a) * ((p : ℝ) - (q : ℝ) * phi m) ^ 2 := by positivity
        nlinarith
      · have hdiff : (phi m + 1) ^ 2 ≤ ((p : ℝ) - (q : ℝ) * phi m) ^ 2 := by
          rcases lt_or_gt_of_ne hp with hpn | hpp
          · have hqp : 1 ≤ q := by
              rcases lt_or_gt_of_ne hq with hqn | hqp
              · exfalso; exact hsame (mul_pos_of_neg_of_neg hpn hqn)
              · exact hqp
            have hpn' : (p : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hpn
            have hqp' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp
            have hneg : (p : ℝ) - (q : ℝ) * phi m ≤ -(phi m + 1) := by nlinarith
            nlinarith
          · have hqn : q ≤ -1 := by
              rcases lt_or_gt_of_ne hq with hqn | hqp
              · exact Int.le_sub_one_of_lt hqn
              · exfalso; exact hsame (mul_pos hpp hqp)
            have hpp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp
            have hqn' : (q : ℝ) ≤ -1 := by exact_mod_cast hqn
            have hpos' : phi m + 1 ≤ (p : ℝ) - (q : ℝ) * phi m := by nlinarith
            nlinarith
        have h2a : 2 * a ≤ log (1 + (phi m)⁻¹) := by
          have hm2 : alp m ≤ log (1 + (phi m)⁻¹) / 2 := min_le_right _ _; linarith
        have hexp_lb : phi m / (phi m + 1) ≤ exp (-2 * a) := by
          have hp0 : 0 < phi m := lt_trans zero_lt_one hphi1
          have h1p : 0 < 1 + (phi m)⁻¹ := by positivity
          have hub : exp (2 * a) ≤ 1 + (phi m)⁻¹ := by
            have := exp_le_exp.mpr h2a
            rwa [Real.exp_log h1p] at this
          rw [show -2 * a = -(2 * a) by ring, exp_neg]
          have hinv : (1 + (phi m)⁻¹)⁻¹ ≤ (exp (2 * a))⁻¹ := inv_anti₀ (exp_pos _) hub
          have heq : (1 + (phi m)⁻¹)⁻¹ = phi m / (phi m + 1) := by field_simp
          rwa [← heq]
        have hprod : phi m / (phi m + 1) * (phi m + 1) ^ 2 = phi m ^ 2 + phi m := by
          have hne : phi m + 1 ≠ 0 := by linarith
          field_simp
        have hterm1 : 0 ≤ exp (2 * a) * ((p : ℝ) * phi m + (q : ℝ)) ^ 2 := by positivity
        nlinarith [exp_pos (-2 * a)]

/-! ### Part 2: Schoen-Delaunay periodic positive solution of `-5 u'' + R (u - u^2) = 0` -/

private noncomputable def pot (R u : ℝ) : ℝ := R * (u ^ 3 / 3 - u ^ 2 / 2)
private noncomputable def uDisc (a : ℝ) : ℝ := (3 / 2 - a) * (3 * a + 3 / 2)
private noncomputable def uMin (a : ℝ) : ℝ := (3 / 2 - a + √(uDisc a)) / 2
private noncomputable def uNeg (a : ℝ) : ℝ := (3 / 2 - a - √(uDisc a)) / 2
private lemma uDisc_pos {a : ℝ} (ha1 : 1 < a) (ha2 : a < 3 / 2) : 0 < uDisc a := by
  unfold uDisc; nlinarith
private lemma uRoots_bounds {a : ℝ} (ha1 : 1 < a) (ha2 : a < 3 / 2) :
    uNeg a < 0 ∧ 0 < uMin a ∧ uMin a < 1 ∧ uMin a - uNeg a = √(uDisc a) := by
  have hd : 0 < uDisc a := uDisc_pos ha1 ha2; have hsq : √(uDisc a) ^ 2 = uDisc a := sq_sqrt hd.le
  have hgt : 3 / 2 - a < √(uDisc a) := by
    have : (3 / 2 - a) ^ 2 < √(uDisc a) ^ 2 := by rw [hsq]; unfold uDisc; nlinarith
    nlinarith [sqrt_nonneg (uDisc a)]
  have hlt : √(uDisc a) < a + 1 / 2 := by
    have : √(uDisc a) ^ 2 < (a + 1 / 2) ^ 2 := by rw [hsq]; unfold uDisc; nlinarith
    nlinarith [sqrt_nonneg (uDisc a)]
  unfold uMin uNeg; exact ⟨by linarith, by linarith, by linarith, by ring⟩
private lemma pot_factor (R a u : ℝ) (ha1 : 1 < a) (ha2 : a < 3 / 2) :
    pot R a - pot R u = (R / 3) * (a - u) * (u - uMin a) * (u - uNeg a) := by
  have hsq : √(uDisc a) ^ 2 = (3 / 2 - a) * (3 * a + 3 / 2) := sq_sqrt (uDisc_pos ha1 ha2).le
  unfold pot uMin uNeg; linear_combination (R / 12) * (a - u) * hsq
private noncomputable def pFq (R a s : ℝ) : ℝ :=
  √((R / 30) * (uMin a + (a - uMin a) * sin s ^ 2 - uNeg a))
private lemma phaseFreq_bounds {R a : ℝ} (hR : 0 < R) (ha1 : 1 < a) (ha2 : a < 3 / 2) (s : ℝ) :
    √((R / 30) * √(uDisc a)) ≤ pFq R a s ∧
    pFq R a s ≤ √((R / 30) * (a - uNeg a)) := by
  have hb := uRoots_bounds ha1 ha2; have hs0 : 0 ≤ sin s ^ 2 := sq_nonneg _
  have hs1 : sin s ^ 2 ≤ 1 := Real.sin_sq_le_one s; have ham : 0 < a - uMin a := by linarith
  refine ⟨sqrt_le_sqrt ?_, sqrt_le_sqrt ?_⟩
  · exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  · exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
private lemma pF_p {R a : ℝ} (hR : 0 < R) (ha1 : 1 < a) (ha2 : a < 3 / 2) (s : ℝ) :
    0 < pFq R a s :=
  lt_of_lt_of_le (sqrt_pos.mpr (mul_pos (by positivity)
    (sqrt_pos.mpr (uDisc_pos ha1 ha2)))) (phaseFreq_bounds hR ha1 ha2 s).1
private noncomputable def hPer (R a : ℝ) : ℝ := ∫ s in (0 : ℝ)..(Real.pi / 2), (pFq R a s)⁻¹
private lemma halfPeriod_continuousOn {R : ℝ} (hR : 0 < R) :
    ContinuousOn (hPer R) (Set.Ioo 1 (3 / 2)) := by
  intro a0 ha0; rw [ContinuousWithinAt]
  obtain ⟨c1, hc1a, hc1⟩ : ∃ c1, 1 < c1 ∧ c1 < a0 := ⟨(1 + a0) / 2, by linarith [ha0.1],
    by linarith [ha0.1]⟩
  obtain ⟨c2, hc2a, hc2⟩ : ∃ c2, a0 < c2 ∧ c2 < 3 / 2 := ⟨(a0 + 3 / 2) / 2, by linarith [ha0.2],
    by linarith [ha0.2]⟩
  have hd_min : 0 < (3 / 2 - c2) * (3 * c1 + 3 / 2) := by nlinarith
  let B : ℝ := (√((R / 30) * √((3 / 2 - c2) * (3 * c1 + 3 / 2))))⁻¹
  have hcont_sub : Continuous (fun p : ℝ × ℝ =>
      (R / 30) * (uMin p.1 + (p.1 - uMin p.1) * sin p.2 ^ 2 - uNeg p.1)) := by
    unfold uMin uNeg uDisc
    fun_prop
  have hF_meas : ∀ᶠ a in nhdsWithin a0 (Set.Ioo 1 (3 / 2)),
      AEStronglyMeasurable (fun s => (pFq R a s)⁻¹)
        (volume.restrict (Set.uIoc 0 (Real.pi / 2))) := by
    filter_upwards [self_mem_nhdsWithin] with a ha; refine Continuous.aestronglyMeasurable ?_
    unfold pFq
    exact Continuous.inv₀ (continuous_sqrt.comp (hcont_sub.comp (Continuous.prodMk_right a)))
      (fun s => ne_of_gt (pF_p hR ha.1 ha.2 s))
  have hF_bound : ∀ᶠ a in nhdsWithin a0 (Set.Ioo 1 (3 / 2)), ∀ᵐ s ∂volume,
      s ∈ Set.uIoc 0 (Real.pi / 2) →
        ‖(pFq R a s)⁻¹‖ ≤ B := by
    have hmem : Set.Ioo c1 c2 ∈ nhdsWithin a0 (Set.Ioo 1 (3 / 2)) :=
      nhdsWithin_le_nhds (Ioo_mem_nhds hc1 hc2a)
    filter_upwards [hmem] with a ha; refine Eventually.of_forall fun s _ => ?_
    have ha1 : 1 < a := lt_trans hc1a ha.1; have ha2 : a < 3 / 2 := lt_trans ha.2 hc2
    have hpos := pF_p hR ha1 ha2 s; rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    refine inv_anti₀ (sqrt_pos.mpr (mul_pos (by positivity) (sqrt_pos.mpr hd_min))) ?_
    refine le_trans (sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt ?_) (by positivity))) (phaseFreq_bounds hR ha1 ha2 s).1
    unfold uDisc; nlinarith [ha.1, ha.2]
  have hF_cont : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 (Real.pi / 2) →
      Tendsto (fun a => (pFq R a s)⁻¹) (nhdsWithin a0 (Set.Ioo 1 (3 / 2)))
        (nhds (pFq R a0 s)⁻¹) := by
    refine Eventually.of_forall fun s _ => tendsto_nhdsWithin_of_tendsto_nhds ?_
    refine Tendsto.inv₀ ?_ (ne_of_gt (pF_p hR ha0.1 ha0.2 s))
    have hc : Continuous (fun a => pFq R a s) :=
      continuous_sqrt.comp (hcont_sub.comp (Continuous.prodMk_left s))
    exact hc.continuousAt
  exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    hF_meas hF_bound (intervalIntegrable_const (μ := volume)) hF_cont
private lemma hP_lt {R : ℝ} (hR : 25 * Real.pi ^ 2 ≤ R) :
    hPer R (11 / 10) < 1 / 2 := by
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR; have hpi : 0 < Real.pi := pi_pos
  have hc_lt : √((R / 30) * √(uDisc (11 / 10))) > Real.pi := by
    have hd : uDisc (11 / 10) = 48 / 25 := by unfold uDisc; norm_num
    have hsd : (4 / 3 : ℝ) < √(uDisc (11 / 10)) := by
      rw [hd]; exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hprod : Real.pi ^ 2 < (R / 30) * √(uDisc (11 / 10)) := by
      have h1 : (5 / 6 : ℝ) * Real.pi ^ 2 ≤ R / 30 := by linarith
      nlinarith [sq_pos_of_pos hpi]
    exact (Real.lt_sqrt hpi.le).mpr hprod
  let C : ℝ := (√((R / 30) * √(uDisc (11 / 10))))⁻¹
  have hint : IntervalIntegrable (fun s => (pFq R (11 / 10) s)⁻¹) volume
      0 (Real.pi / 2) := by
    refine Continuous.intervalIntegrable ?_ _ _
    unfold pFq
    exact Continuous.inv₀ (by fun_prop) (fun s => ne_of_gt (pF_p hR0 (by norm_num) (by norm_num) s))
  have hle : hPer R (11 / 10) ≤ ∫ _ in (0 : ℝ)..(Real.pi / 2), C := by
    refine intervalIntegral.integral_mono_on (by positivity) hint intervalIntegrable_const ?_
    intro s _
    exact inv_anti₀ (lt_trans hpi hc_lt)
      (phaseFreq_bounds hR0 (by norm_num) (by norm_num) s).1
  have hconst : (∫ _ in (0 : ℝ)..(Real.pi / 2), C) = (Real.pi / 2) * C := by simp
  have hClt : C < Real.pi⁻¹ := inv_strictAnti₀ hpi hc_lt
  have hmul : (Real.pi / 2) * C < (Real.pi / 2) * Real.pi⁻¹ :=
    mul_lt_mul_of_pos_left hClt (by positivity)
  have hcancel : (Real.pi / 2) * Real.pi⁻¹ = 1 / 2 := by field_simp
  linarith
private lemma ex_hg {R : ℝ} (hR : 25 * Real.pi ^ 2 ≤ R) :
    ∃ a2 : ℝ, 11 / 10 < a2 ∧ a2 < 3 / 2 ∧ 1 / 2 < hPer R a2 := by
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  let d : ℝ := min (1 / 2) (exp (-2 * √(R / 12)))
  have hd_pos : 0 < d := lt_min (by norm_num) (exp_pos _); have hd_le : d ≤ 1 / 2 := min_le_left _ _
  let a2 : ℝ := 3 / 2 - d ^ 2 / 6
  have ha2_lo : 11 / 10 < a2 := by
    have : d ^ 2 ≤ 1 / 4 := by nlinarith
    simp only [a2]; linarith
  have ha2_hi : a2 < 3 / 2 := by simp only [a2]; linarith [sq_pos_of_pos hd_pos]
  refine ⟨a2, ha2_lo, ha2_hi, ?_⟩
  have hdisc_le : √(uDisc a2) ≤ d := by
    rw [← sqrt_sq hd_pos.le]; refine sqrt_le_sqrt ?_
    unfold uDisc; simp only [a2]; nlinarith [sq_nonneg d]
  have hsd_pos : 0 < √d := sqrt_pos.mpr hd_pos
  have hsd_lt_one : √d < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  have hone_le_pi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
  have hf_cont : Continuous (fun s => (pFq R a2 s)⁻¹) := by
    unfold pFq
    exact Continuous.inv₀ (by fun_prop) (fun s => ne_of_gt (pF_p hR0 (by linarith) ha2_hi s))
  have hsub : (∫ s in √d..(1 : ℝ), (pFq R a2 s)⁻¹) ≤ hPer R a2 := by
    unfold hPer
    have h1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf_cont.intervalIntegrable 0 √d) (hf_cont.intervalIntegrable √d 1)).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf_cont.intervalIntegrable 0 1) (hf_cont.intervalIntegrable 1 (Real.pi / 2))).symm
    have hnn1 : 0 ≤ ∫ s in (0 : ℝ)..√d, (pFq R a2 s)⁻¹ :=
      intervalIntegral.integral_nonneg hsd_pos.le
        (fun s _ => inv_nonneg.mpr (pF_p hR0 (by linarith) ha2_hi s).le)
    have hnn2 : 0 ≤ ∫ s in (1 : ℝ)..(Real.pi / 2), (pFq R a2 s)⁻¹ :=
      intervalIntegral.integral_nonneg hone_le_pi2
        (fun s _ => inv_nonneg.mpr (pF_p hR0 (by linarith) ha2_hi s).le)
    linarith
  have hpt : ∀ s ∈ Set.Icc √d 1, (√(R / 12))⁻¹ * s⁻¹ ≤ (pFq R a2 s)⁻¹ := by
    intro s hs; have hs_pos : 0 < s := lt_of_lt_of_le hsd_pos hs.1
    have hd_s2 : d ≤ s ^ 2 := by
      have := mul_self_le_mul_self hsd_pos.le hs.1
      rwa [Real.mul_self_sqrt hd_pos.le, ← sq] at this
    have hsin2 : sin s ^ 2 ≤ s ^ 2 := by
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := sin) (f' := cos)
        (s := Set.Icc 0 s) (fun z _ => (hasDerivAt_sin z).hasDerivWithinAt)
        (fun z _ => by rw [norm_eq_abs]; exact Real.abs_cos_le_one z)
        (convex_Icc 0 s) (Set.left_mem_Icc.mpr hs_pos.le) (Set.right_mem_Icc.mpr hs_pos.le)
      simp only [Real.sin_zero, sub_zero, one_mul, norm_eq_abs] at hmv
      have := mul_self_le_mul_self (abs_nonneg _) hmv
      simpa only [← sq, sq_abs] using this
    have hb := uRoots_bounds (by linarith : 1 < a2) ha2_hi
    have harg : uMin a2 + (a2 - uMin a2) * sin s ^ 2 - uNeg a2 ≤ (5 / 2) * s ^ 2 := by
      have : a2 - uMin a2 < 3 / 2 := by linarith
      nlinarith [sq_nonneg (sin s)]
    have hpf : pFq R a2 s ≤ √(R / 12) * s := by
      have hrhs : √(R / 12) * s = √((R / 12) * s ^ 2) := by
        rw [sqrt_mul (by positivity), sqrt_sq hs_pos.le]
      rw [hrhs]; refine sqrt_le_sqrt ?_
      have hm := mul_le_mul_of_nonneg_left harg (by positivity : 0 ≤ R / 30); linarith
    rw [← mul_inv]; exact inv_anti₀ (pF_p hR0 (by linarith) ha2_hi s) hpf
  have hinv_cont : ContinuousOn (fun s : ℝ => s⁻¹) (Set.uIcc √d 1) :=
    ContinuousOn.inv₀ continuousOn_id fun s hs => by
      rw [Set.uIcc_of_le hsd_lt_one.le] at hs; exact ne_of_gt (lt_of_lt_of_le hsd_pos hs.1)
  have hg_int : IntervalIntegrable (fun s : ℝ => (√(R / 12))⁻¹ * s⁻¹) volume √d 1 :=
    hinv_cont.intervalIntegrable.const_mul _
  have hmono : (∫ s in √d..(1 : ℝ), (√(R / 12))⁻¹ * s⁻¹) ≤ ∫ s in √d..(1 : ℝ), (pFq R a2 s)⁻¹ :=
    intervalIntegral.integral_mono_on hsd_lt_one.le hg_int (hf_cont.intervalIntegrable _ _) hpt
  have hint_inv : (∫ s in √d..(1 : ℝ), s⁻¹) = log 1 - log √d :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hasDerivAt_log (by
        rw [Set.uIcc_of_le hsd_lt_one.le] at hs
        exact ne_of_gt (lt_of_lt_of_le hsd_pos hs.1)))
      hinv_cont.intervalIntegrable
  have heval : (∫ s in √d..(1 : ℝ), (√(R / 12))⁻¹ * s⁻¹) =
      (√(R / 12))⁻¹ * (-log d / 2) := by
    rw [intervalIntegral.integral_const_mul, hint_inv, Real.log_one, zero_sub,
      Real.log_sqrt hd_pos.le]
    ring
  have hlog : 2 * √(R / 12) ≤ -log d := by
    have hle : d ≤ exp (-2 * √(R / 12)) := min_le_right _ _
    have := Real.log_le_log hd_pos hle
    rw [Real.log_exp] at this; linarith
  have hge1 : 1 ≤ (√(R / 12))⁻¹ * (-log d / 2) := by
    have hsr : 0 < √(R / 12) := by positivity
    rw [le_inv_mul_iff₀ hsr]; linarith
  linarith
private lemma exists_unit_period_peak {R : ℝ} (hR : 25 * Real.pi ^ 2 ≤ R) :
    ∃ a : ℝ, 1 < a ∧ a < 3 / 2 ∧ hPer R a = 1 / 2 := by
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  rcases ex_hg hR with ⟨a2, ha2_lo, ha2_hi, ha2_gt⟩
  have hcont : ContinuousOn (hPer R) (Set.Icc (11 / 10) a2) :=
    (halfPeriod_continuousOn hR0).mono (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (hPer R (11 / 10)) (hPer R a2) := ⟨(hP_lt hR).le, ha2_gt.le⟩
  rcases intermediate_value_Icc ha2_lo.le hcont hmem with ⟨a, ha, hval⟩
  exact ⟨a, by linarith [ha.1], by linarith [ha.2], hval⟩
private lemma smooth_inverse_of_pos_deriv {w F s : ℝ → ℝ}
    (hw_smooth : ContDiff ℝ ↑(⊤ : ℕ∞) w) (hw_pos : ∀ y, 0 < w y)
    (hF_deriv : ∀ y, HasDerivAt F (w y)⁻¹ y)
    (hsF : ∀ y, s (F y) = y) (hFs : ∀ x, F (s x) = x) :
    ContDiff ℝ ↑(⊤ : ℕ∞) s ∧ ∀ x, HasDerivAt s (w (s x)) x := by
  have hF_mono : StrictMono F := strictMono_of_deriv_pos fun y => by
    rw [(hF_deriv y).deriv]; exact inv_pos.mpr (hw_pos y)
  let e : ℝ ≃o ℝ :=
    { toFun := F
      invFun := s
      left_inv := hsF
      right_inv := hFs
      map_rel_iff' := hF_mono.le_iff_le }
  have hs_cont : Continuous s := e.toHomeomorph.symm.continuous
  have hs_deriv : ∀ x, HasDerivAt s (w (s x)) x := fun x => by
    have hne : (w (s x))⁻¹ ≠ 0 := inv_ne_zero (hw_pos (s x)).ne'
    have h1 := HasDerivAt.of_local_left_inverse hs_cont.continuousAt (hF_deriv (s x)) hne
      (Eventually.of_forall hFs)
    simpa [inv_inv] using h1
  have hs_n : ∀ k : ℕ, ContDiff ℝ k s := by
    intro k
    induction k with
    | zero => exact contDiff_zero.mpr hs_cont
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
        contDiff_succ_iff_deriv]
      refine ⟨fun x => (hs_deriv x).differentiableAt, by simp, ?_⟩
      have hdeq : deriv s = w ∘ s := funext fun x => (hs_deriv x).deriv; rw [hdeq]
      exact (hw_smooth.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).comp ih
  exact ⟨contDiff_infty.mpr hs_n, hs_deriv⟩
private lemma ex_dl {R : ℝ} (hR : 25 * Real.pi ^ 2 ≤ R) :
    ∃ (u : ℝ → ℝ) (a umin E : ℝ), ContDiff ℝ ↑(⊤ : ℕ∞) u ∧
      0 < umin ∧ umin < 1 ∧ 1 < a ∧ a < 3 / 2 ∧ E < 0 ∧
      E = pot R umin ∧ E = pot R a ∧
      (∀ θ, u (θ + 1) = u θ) ∧
      (∀ θ, umin ≤ u θ ∧ u θ ≤ a) ∧
      (∀ θ, u θ = umin ↔ ∃ k : ℤ, θ = 1 / 2 + (k : ℝ)) ∧
      (∀ θ, (5 / 2 : ℝ) * (deriv u θ) ^ 2 + pot R (u θ) = E) ∧
      (∀ θ, -5 * deriv (deriv u) θ + R * u θ = R * (u θ) ^ 2) := by
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  rcases exists_unit_period_peak hR with ⟨a, ha1, ha2, hhalf⟩; have hb := uRoots_bounds ha1 ha2
  let w : ℝ → ℝ := pFq R a; have hw_pos : ∀ y, 0 < w y := pF_p hR0 ha1 ha2
  have hw_arg_pos : ∀ y, 0 < (R / 30) * (uMin a + (a - uMin a) * sin y ^ 2 - uNeg a) :=
    fun y => by
      have hs0 : 0 ≤ sin y ^ 2 := sq_nonneg _; have ham : 0 < a - uMin a := by linarith
      have hsd : 0 < √(uDisc a) := sqrt_pos.mpr (uDisc_pos ha1 ha2)
      exact mul_pos (by positivity) (by nlinarith)
  have hw_smooth : ContDiff ℝ ↑(⊤ : ℕ∞) w := by
    refine ContDiff.sqrt ?_ (fun y => (hw_arg_pos y).ne')
    fun_prop
  have hwi_cont : Continuous (fun y => (w y)⁻¹) :=
    (hw_smooth.continuous).inv₀ (fun y => (hw_pos y).ne')
  let F : ℝ → ℝ := fun y => ∫ τ in (Real.pi / 2)..y, (w τ)⁻¹
  have hF_deriv : ∀ y, HasDerivAt F (w y)⁻¹ y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hwi_cont.intervalIntegrable _ _)
      (hwi_cont.stronglyMeasurableAtFilter _ _) hwi_cont.continuousAt
  have hF_mono : StrictMono F := strictMono_of_deriv_pos fun y => by
    rw [(hF_deriv y).deriv]; exact inv_pos.mpr (hw_pos y)
  have hw_per : ∀ y, w (y + Real.pi) = w y := fun y => by
    simp only [w, pFq, Real.sin_add_pi, neg_sq]
  have hw_even : ∀ y, w (-y) = w y := fun y => by
    simp only [w, pFq, Real.sin_neg, neg_sq]
  have hint_pi : (∫ τ in (0 : ℝ)..Real.pi, (w τ)⁻¹) = 1 := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hwi_cont.intervalIntegrable 0 (Real.pi / 2))
      (hwi_cont.intervalIntegrable (Real.pi / 2) Real.pi)).symm
    have hsecond : (∫ τ in (Real.pi / 2)..Real.pi, (w τ)⁻¹) =
        ∫ τ in (0 : ℝ)..(Real.pi / 2), (w τ)⁻¹ := by
      have hsub := intervalIntegral.integral_comp_sub_left (fun τ => (w τ)⁻¹) Real.pi
        (a := 0) (b := Real.pi / 2)
      rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hsub; rw [← hsub]
      refine intervalIntegral.integral_congr fun τ _ => ?_
      have : w (Real.pi - τ) = w τ := by
        rw [show Real.pi - τ = -τ + Real.pi by ring, hw_per, hw_even]
      exact congrArg Inv.inv this
    have hfirst : (∫ τ in (0 : ℝ)..(Real.pi / 2), (w τ)⁻¹) = 1 / 2 := hhalf; linarith
  have hF_step : ∀ y, F (y + Real.pi) = F y + 1 := fun y => by
    have hdiff : ∀ z, HasDerivAt (fun t => F (t + Real.pi) - F t) 0 z := fun z => by
      have h1 : HasDerivAt (fun t => F (t + Real.pi)) (w z)⁻¹ z := by
        have hc := (hF_deriv (z + Real.pi)).comp z ((hasDerivAt_id z).add_const Real.pi)
        rw [hw_per, mul_one] at hc; exact hc
      have h2 := h1.sub (hF_deriv z); rw [sub_self] at h2; exact h2
    have hconst : F (y + Real.pi) - F y = F (0 + Real.pi) - F 0 :=
      is_const_of_deriv_eq_zero (fun z => (hdiff z).differentiableAt) (fun z => (hdiff z).deriv) y 0
    have h0 : F (0 + Real.pi) - F 0 = ∫ τ in (0 : ℝ)..Real.pi, (w τ)⁻¹ := by
      simp only [F, zero_add]
      have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hwi_cont.intervalIntegrable 0 (Real.pi / 2))
        (hwi_cont.intervalIntegrable (Real.pi / 2) Real.pi)
      have hs := intervalIntegral.integral_symm (μ := volume)
        (f := fun τ => (w τ)⁻¹) 0 (Real.pi / 2)
      linarith
    linarith
  have hF_zstep : ∀ (k : ℤ) (y : ℝ), F (y + (k : ℝ) * Real.pi) = F y + (k : ℝ) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro y; simp
    | succ n ih =>
      intro y; push_cast
      have harg : y + ((n : ℝ) + 1) * Real.pi = (y + (n : ℝ) * Real.pi) + Real.pi := by ring
      have ih' : F (y + (n : ℝ) * Real.pi) = F y + (n : ℝ) := by simpa using ih y
      rw [harg, hF_step, ih', add_assoc]
    | pred n ih =>
      intro y; push_cast; have h := hF_step (y + (-(n : ℝ) - 1) * Real.pi)
      have harg : y + (-(n : ℝ) - 1) * Real.pi + Real.pi = y + (-(n : ℝ)) * Real.pi := by ring
      have ih' : F (y + (-(n : ℝ)) * Real.pi) = F y + (-(n : ℝ)) := by simpa using ih y
      rw [harg, ih'] at h; linarith
  have hF_surj : Function.Surjective F := fun x => by
    let k1 : ℤ := Int.floor x - 1; let k2 : ℤ := Int.ceil x + 1
    have hF0 : F (Real.pi / 2) = 0 := by simp [F]
    have hlo : F (Real.pi / 2 + (k1 : ℝ) * Real.pi) ≤ x := by
      rw [hF_zstep, hF0, zero_add]; simp only [k1, Int.cast_sub, Int.cast_one]
      linarith [Int.floor_le x]
    have hhi : x ≤ F (Real.pi / 2 + (k2 : ℝ) * Real.pi) := by
      rw [hF_zstep, hF0, zero_add]; simp only [k2, Int.cast_add, Int.cast_one]
      linarith [Int.le_ceil x]
    have hle : Real.pi / 2 + (k1 : ℝ) * Real.pi ≤ Real.pi / 2 + (k2 : ℝ) * Real.pi :=
      hF_mono.le_iff_le.mp (le_trans hlo hhi)
    have hFc : Continuous F := continuous_iff_continuousAt.mpr fun z => (hF_deriv z).continuousAt
    rcases intermediate_value_Icc hle hFc.continuousOn ⟨hlo, hhi⟩ with ⟨y, _, hy⟩; exact ⟨y, hy⟩
  let s : ℝ → ℝ := Function.surjInv hF_surj
  have hFs : ∀ x, F (s x) = x := Function.surjInv_eq hF_surj
  have hsF : ∀ y, s (F y) = y := fun y => hF_mono.injective (hFs (F y))
  rcases smooth_inverse_of_pos_deriv hw_smooth hw_pos hF_deriv hsF hFs with ⟨hs_smooth, hs_deriv⟩
  have hs_step : ∀ θ, s (θ + 1) = s θ + Real.pi := fun θ =>
    hF_mono.injective (by rw [hFs, hF_step, hFs])
  have hs_half : ∀ k : ℤ, s (1 / 2 + (k : ℝ)) = ((k : ℝ) + 1) * Real.pi := fun k => by
    apply hF_mono.injective
    rw [hFs, show ((k : ℝ) + 1) * Real.pi = 0 + ((k + 1 : ℤ) : ℝ) * Real.pi by push_cast; ring,
      hF_zstep]
    have hF0 : F 0 = -(1 / 2 : ℝ) := by
      simp only [F]; rw [intervalIntegral.integral_symm]; exact neg_inj.mpr hhalf
    rw [hF0]; push_cast; ring
  let u : ℝ → ℝ := fun θ => uMin a + (a - uMin a) * sin (s θ) ^ 2
  have hu_smooth : ContDiff ℝ ↑(⊤ : ℕ∞) u := by simp only [u]; fun_prop
  have hu_deriv : ∀ θ, HasDerivAt u
      (2 * (a - uMin a) * sin (s θ) * cos (s θ) * w (s θ)) θ := fun θ => by
    have h1 : HasDerivAt (fun t => sin (s t)) (cos (s θ) * w (s θ)) θ :=
      (hasDerivAt_sin (s θ)).comp θ (hs_deriv θ)
    have h2 : HasDerivAt (fun t => sin (s t) ^ 2)
        (2 * sin (s θ) * (cos (s θ) * w (s θ))) θ := by
      have hm : HasDerivAt (fun t => sin (s t) * sin (s t)) (cos (s θ) * w (s θ) * sin (s θ) +
            sin (s θ) * (cos (s θ) * w (s θ))) θ := h1.mul h1
      have hv : cos (s θ) * w (s θ) * sin (s θ) + sin (s θ) * (cos (s θ) * w (s θ)) =
          2 * sin (s θ) * (cos (s θ) * w (s θ)) := by ring
      simpa only [sq] using (hv ▸ hm)
    have h3 : HasDerivAt u (0 + (a - uMin a) * (2 * sin (s θ) * (cos (s θ) * w (s θ)))) θ :=
      (hasDerivAt_const θ (uMin a)).add (h2.const_mul (a - uMin a))
    simpa only [show 0 + (a - uMin a) * (2 * sin (s θ) * (cos (s θ) * w (s θ))) =
      2 * (a - uMin a) * sin (s θ) * cos (s θ) * w (s θ) by ring] using h3
  have hw_sq : ∀ y, w y ^ 2 = (R / 30) * (uMin a + (a - uMin a) * sin y ^ 2 - uNeg a) :=
    fun y => sq_sqrt (hw_arg_pos y).le
  have hw_deriv : ∀ y, HasDerivAt w
      ((R / 30) * (a - uMin a) * sin y * cos y / w y) y := fun y => by
    have hs1 : HasDerivAt (fun t => sin t ^ 2) (2 * sin y * cos y) y := by
      have hm : HasDerivAt (fun t => sin t * sin t) (cos y * sin y + sin y * cos y) y :=
        (hasDerivAt_sin y).mul (hasDerivAt_sin y)
      have hv : cos y * sin y + sin y * cos y =
          2 * sin y * cos y := by ring
      simpa only [sq] using (hv ▸ hm)
    have h1 : HasDerivAt (fun t => (R / 30) * (uMin a + (a - uMin a) * sin t ^ 2 - uNeg a))
        ((R / 30) * (0 + (a - uMin a) * (2 * sin y * cos y) - 0)) y :=
      (((hasDerivAt_const y (uMin a)).add (hs1.const_mul (a - uMin a))).sub
        (hasDerivAt_const y (uNeg a))).const_mul (R / 30)
    have h2 := h1.sqrt (hw_arg_pos y).ne'
    have hval : (R / 30) * (0 + (a - uMin a) * (2 * sin y * cos y) - 0) / (2 * w y) =
        (R / 30) * (a - uMin a) * sin y * cos y / w y := by
      have hne : w y ≠ 0 := (hw_pos y).ne'; field_simp; ring
    simpa only [w, pFq] using (hval ▸ h2)
  have hu_ham : ∀ θ, (5 / 2 : ℝ) * (deriv u θ) ^ 2 + pot R (u θ) = pot R a := fun θ => by
    rw [(hu_deriv θ).deriv]; have hpf := pot_factor R a (u θ) ha1 ha2; have hws := hw_sq (s θ)
    have hcos : a - u θ = (a - uMin a) * cos (s θ) ^ 2 := by
      simp only [u]; linear_combination -(a - uMin a) * Real.sin_sq_add_cos_sq (s θ)
    have hsin : u θ - uMin a = (a - uMin a) * sin (s θ) ^ 2 := by simp only [u]; ring
    have heq : (5 / 2 : ℝ) * (2 * (a - uMin a) * sin (s θ) * cos (s θ) * w (s θ)) ^ 2 =
        pot R a - pot R (u θ) := by
      rw [hpf, hcos, hsin]
      calc (5 / 2 : ℝ) * (2 * (a - uMin a) * sin (s θ) * cos (s θ) * w (s θ)) ^ 2
          = 10 * (a - uMin a) ^ 2 * sin (s θ) ^ 2 * cos (s θ) ^ 2 * w (s θ) ^ 2 := by ring
        _ = 10 * (a - uMin a) ^ 2 * sin (s θ) ^ 2 * cos (s θ) ^ 2 *
              ((R / 30) * (u θ - uNeg a)) := by rw [hws]
        _ = R / 3 * ((a - uMin a) * cos (s θ) ^ 2) *
              ((a - uMin a) * sin (s θ) ^ 2) * (u θ - uNeg a) := by ring
    linarith
  have hu_ode : ∀ θ, -5 * deriv (deriv u) θ + R * u θ = R * (u θ) ^ 2 := fun θ => by
    have hdeq : deriv u = fun t =>
        2 * (a - uMin a) * sin (s t) * cos (s t) * w (s t) :=
      funext fun t => (hu_deriv t).deriv
    rw [hdeq]
    have hsc : HasDerivAt (fun t => sin (s t) * cos (s t))
        ((cos (s θ) ^ 2 - sin (s θ) ^ 2) * w (s θ)) θ := by
      have h1 : HasDerivAt (fun t => sin (s t)) (cos (s θ) * w (s θ)) θ :=
        (hasDerivAt_sin (s θ)).comp θ (hs_deriv θ)
      have h2 : HasDerivAt (fun t => cos (s t)) (-sin (s θ) * w (s θ)) θ :=
        (hasDerivAt_cos (s θ)).comp θ (hs_deriv θ)
      have hm := h1.mul h2
      have hv : cos (s θ) * w (s θ) * cos (s θ) + sin (s θ) * (-sin (s θ) * w (s θ)) =
          (cos (s θ) ^ 2 - sin (s θ) ^ 2) * w (s θ) := by ring
      exact hv ▸ hm
    have hwc : HasDerivAt (fun t => w (s t))
        ((R / 30) * (a - uMin a) * sin (s θ) * cos (s θ)) θ := by
      have h1 : HasDerivAt (fun t => w (s t))
          (((R / 30) * (a - uMin a) * sin (s θ) * cos (s θ) / w (s θ)) * w (s θ)) θ :=
        (hw_deriv (s θ)).comp θ (hs_deriv θ)
      rwa [div_mul_cancel₀ _ (hw_pos (s θ)).ne'] at h1
    have h2d := ((hsc.const_mul (2 * (a - uMin a))).mul hwc)
    have h2d' : HasDerivAt (fun t => (2 * (a - uMin a) * (sin (s t) * cos (s t))) * w (s t))
        (2 * (a - uMin a) * ((cos (s θ) ^ 2 - sin (s θ) ^ 2) * w (s θ)) * w (s θ) +
          2 * (a - uMin a) * (sin (s θ) * cos (s θ)) *
            ((R / 30) * (a - uMin a) * sin (s θ) * cos (s θ))) θ := h2d
    have h2d'' : deriv (fun t => 2 * (a - uMin a) * sin (s t) * cos (s t) * w (s t)) θ =
        2 * (a - uMin a) * (cos (s θ) ^ 2 - sin (s θ) ^ 2) * w (s θ) ^ 2 +
          (R / 15) * (a - uMin a) ^ 2 * sin (s θ) ^ 2 * cos (s θ) ^ 2 := by
      have hfn : (fun t => 2 * (a - uMin a) * sin (s t) * cos (s t) * w (s t)) =
          (fun t => (2 * (a - uMin a) * (sin (s t) * cos (s t))) * w (s t)) := by
        ext t; ring
      rw [hfn, h2d'.deriv]; ring
    rw [h2d'', hw_sq (s θ)]
    have hcs : cos (s θ) ^ 2 = 1 - sin (s θ) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (s θ)]
    rw [hcs]
    have hdsq : √(uDisc a) ^ 2 = (3 / 2 - a) * (3 * a + 3 / 2) := sq_sqrt (uDisc_pos ha1 ha2).le
    simp only [u, uMin, uNeg]; linear_combination -(R / 12) * hdsq
  have hE_neg : pot R a < 0 := by
    unfold pot
    have hneg : a ^ 3 / 3 - a ^ 2 / 2 < 0 := by
      have : a ^ 2 * (a - 3 / 2) < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
      linarith
    exact mul_neg_of_pos_of_neg hR0 hneg
  have hE_umin : pot R a = pot R (uMin a) := by
    have := pot_factor R a (uMin a) ha1 ha2
    linarith [show (R / 3) * (a - uMin a) * (uMin a - uMin a) * (uMin a - uNeg a) = 0 by ring]
  refine ⟨u, a, uMin a, pot R a, hu_smooth, hb.2.1, hb.2.2.1, ha1, ha2, hE_neg, hE_umin, rfl, ?_,
    ?_, ?_, hu_ham, hu_ode⟩
  · intro θ; simp only [u, hs_step, Real.sin_add_pi, neg_sq]
  · intro θ; have ham : 0 < a - uMin a := by linarith
    exact ⟨by nlinarith [sq_nonneg (sin (s θ))], by nlinarith [Real.sin_sq_le_one (s θ)]⟩
  · intro θ; have ham : a - uMin a ≠ 0 := by linarith
    simp only [u, add_eq_left, mul_eq_zero, ham, false_or, sq_eq_zero_iff, Real.sin_eq_zero_iff]
    constructor
    · rintro ⟨m, hm⟩; refine ⟨m - 1, ?_⟩
      have h1 := hs_half (m - 1); rw [Int.cast_sub, Int.cast_one, sub_add_cancel] at h1
      have hs_inj : Function.Injective s := fun x y hxy => by rw [← hFs x, ← hFs y, hxy]
      exact hs_inj (by rw [← hm, ← h1, Int.cast_sub, Int.cast_one])
    · rintro ⟨k, rfl⟩; exact ⟨k + 1, by rw [hs_half]; push_cast; ring⟩

/-! ### Part 3A: The compact connected smooth 6-manifolds `Sol_{A_m} x S^3` and metric family -/

private noncomputable def rZr (m : ℕ) : ℝ := max (25 * Real.pi ^ 2) (5 * lam m ^ 2)
private lemma rZ_g (m : ℕ) : 25 * Real.pi ^ 2 ≤ rZr m := le_max_left _ _
private lemma rZero_ge_lam (m : ℕ) : 5 * lam m ^ 2 ≤ rZr m := le_max_right _ _
private lemma rZ_p (m : ℕ) : 0 < rZr m := lt_of_lt_of_le (by positivity) (rZ_g m)
private lemma rZero_one : rZr 1 = 25 * Real.pi ^ 2 := by
  refine max_eq_left ?_
  have hl : lam 1 ^ 2 < 1 := by nlinarith [lam_one_lt_one, lm_p (le_rfl : 1 ≤ 1)]
  have hp : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  linarith
private noncomputable def radSq (m : ℕ) : ℝ := 6 / (rZr m + 2 * lam m ^ 2)
private lemma radSq_pos (m : ℕ) : 0 < radSq m :=
  div_pos (by norm_num) (by linarith [rZ_p m, sq_nonneg (lam m)])
private lemma inv_radSq (m : ℕ) : (radSq m)⁻¹ = (rZr m + 2 * lam m ^ 2) / 6 := by
  unfold radSq; rw [inv_div]
private noncomputable def uDl (m : ℕ) : ℝ → ℝ := (ex_dl (rZ_g m)).choose
private lemma uSpc (m : ℕ) : ∃ (a umin E : ℝ), ContDiff ℝ ↑(⊤ : ℕ∞) (uDl m) ∧
      0 < umin ∧ umin < 1 ∧ 1 < a ∧ a < 3 / 2 ∧ E < 0 ∧
      E = pot (rZr m) umin ∧ E = pot (rZr m) a ∧
      (∀ θ, uDl m (θ + 1) = uDl m θ) ∧
      (∀ θ, umin ≤ uDl m θ ∧ uDl m θ ≤ a) ∧
      (∀ θ, uDl m θ = umin ↔ ∃ k : ℤ, θ = 1 / 2 + (k : ℝ)) ∧
      (∀ θ, (5 / 2 : ℝ) * (deriv (uDl m) θ) ^ 2 + pot (rZr m) (uDl m θ) = E) ∧
      (∀ θ, -5 * deriv (deriv (uDl m)) θ + rZr m * uDl m θ = rZr m * (uDl m θ) ^ 2) :=
  (ex_dl (rZ_g m)).choose_spec
private lemma uDel_smooth (m : ℕ) : ContDiff ℝ ↑(⊤ : ℕ∞) (uDl m) := by
  rcases uSpc m with ⟨_, _, _, h, _⟩; exact h
private lemma uDel_periodic (m : ℕ) (θ : ℝ) : uDl m (θ + 1) = uDl m θ := by
  rcases uSpc m with ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h θ
private lemma uDel_zperiodic (m : ℕ) (θ : ℝ) (k : ℤ) : uDl m (θ + (k : ℝ)) = uDl m θ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast; rw [show θ + ((n : ℝ) + 1) = (θ + (n : ℝ)) + 1 by ring, uDel_periodic]
    simpa using ih
  | pred n ih =>
    push_cast
    rw [← uDel_periodic m (θ + (-(n : ℝ) - 1)),
      show θ + (-(n : ℝ) - 1) + 1 = θ + (-(n : ℝ)) by ring]
    simpa using ih
private lemma uPos (m : ℕ) (θ : ℝ) : 0 < uDl m θ := by
  rcases uSpc m with ⟨_, umin, _, _, h0, _, _, _, _, _, _, _, hb, _⟩
  exact lt_of_lt_of_le h0 (hb θ).1
private def S3 : Type :=
  { w : Fin 4 → ℝ // w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 = 1 }
private instance : TopologicalSpace S3 := instTopologicalSpaceSubtype
private instance : T2Space S3 := inferInstanceAs (T2Space { w : Fin 4 → ℝ //
  w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 = 1 })
private instance : SecondCountableTopology S3 :=
  inferInstanceAs (SecondCountableTopology { w : Fin 4 → ℝ //
    w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 = 1 })
private instance : CompactSpace S3 := by
  rw [← isCompact_univ_iff]
  have hbox : IsCompact (Set.univ.pi fun _ : Fin 4 => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hcl : IsClosed { w : Fin 4 → ℝ | w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 = 1 } :=
    isClosed_eq (by fun_prop) continuous_const
  have hsub : { w : Fin 4 → ℝ | w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 = 1 } ⊆
      Set.univ.pi fun _ : Fin 4 => Set.Icc (-1 : ℝ) 1 := by
    intro w hw i _; have hw' : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 = 1 := hw
    have h1 : w i ^ 2 ≤ 1 := by
      fin_cases i
      · change w 0 ^ 2 ≤ 1; linarith [hw', sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
      · change w 1 ^ 2 ≤ 1; linarith [hw', sq_nonneg (w 0), sq_nonneg (w 2), sq_nonneg (w 3)]
      · change w 2 ^ 2 ≤ 1; linarith [hw', sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 3)]
      · change w 3 ^ 2 ≤ 1; linarith [hw', sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
    exact ⟨by nlinarith, by nlinarith⟩
  exact isCompact_iff_isCompact_univ.mp (hbox.of_isClosed_subset hcl hsub)
private def sq3 (y : Fin 3 → ℝ) : ℝ := y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2
private lemma sq3_nonneg (y : Fin 3 → ℝ) : 0 ≤ sq3 y := by unfold sq3; positivity
private lemma q3_p (y : Fin 3 → ℝ) : 0 < 1 + sq3 y := by linarith [sq3_nonneg y]
private lemma sq3_eq_zero_iff (y : Fin 3 → ℝ) : sq3 y = 0 ↔ y = 0 := by
  constructor
  · intro h; ext i
    unfold sq3 at h
    fin_cases i
    · change y 0 = 0; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
    · change y 1 = 0; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
    · change y 2 = 0; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
  · rintro rfl; simp [sq3]
private noncomputable def sSt (b : Bool) : OpenPartialHomeomorph S3 (Fin 3 → ℝ) :=
  let sgn : ℝ := if b then 1 else -1
  { toFun := fun w i => w.1 i.castSucc / (1 + sgn * w.1 3)
    invFun := fun y =>
      ⟨fun k =>
        if h : k.1 < 3 then 2 * y ⟨k.1, h⟩ / (1 + sq3 y)
        else sgn * (1 - sq3 y) / (1 + sq3 y), by
        have hne : 1 + sq3 y ≠ 0 := (q3_p y).ne'
        have hsgn : sgn ^ 2 = 1 := by cases b <;> simp [sgn]
        simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 4).1 = 3 from rfl, Nat.lt_irrefl, ↓reduceDIte,
          show (0 : ℕ) < 3 by norm_num, show (1 : ℕ) < 3 by norm_num,
          show (2 : ℕ) < 3 by norm_num]
        change (2 * y 0 / (1 + sq3 y)) ^ 2 + (2 * y 1 / (1 + sq3 y)) ^ 2 +
            (2 * y 2 / (1 + sq3 y)) ^ 2 + (sgn * (1 - sq3 y) / (1 + sq3 y)) ^ 2 = 1
        field_simp
        rw [hsgn]; unfold sq3
        ring⟩
    source := { w : S3 | 1 + sgn * w.1 3 ≠ 0 }
    target := Set.univ
    map_source' := fun _ _ => Set.mem_univ _
    map_target' := fun y _ => by
      have hne : 1 + sq3 y ≠ 0 := (q3_p y).ne'; have hsgn : sgn ^ 2 = 1 := by cases b <;> simp [sgn]
      change 1 + sgn * (sgn * (1 - sq3 y) / (1 + sq3 y)) ≠ 0
      have hval : 1 + sgn * (sgn * (1 - sq3 y) / (1 + sq3 y)) = 2 / (1 + sq3 y) := by
        field_simp; linear_combination (1 - sq3 y) * hsgn
      rw [hval]; positivity
    left_inv' := fun w hw => by
      have hw1 : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 + w.1 3 ^ 2 = 1 := w.2
      have hsgn : sgn ^ 2 = 1 := by cases b <;> simp [sgn]
      have hden : (1 + sgn * w.1 3 : ℝ) ≠ 0 := hw
      have hsq : sq3 (fun i : Fin 3 => w.1 i.castSucc / (1 + sgn * w.1 3)) =
          (1 - sgn * w.1 3) / (1 + sgn * w.1 3) := by
        unfold sq3
        change (w.1 0 / (1 + sgn * w.1 3)) ^ 2 + (w.1 1 / (1 + sgn * w.1 3)) ^ 2 +
          (w.1 2 / (1 + sgn * w.1 3)) ^ 2 = (1 - sgn * w.1 3) / (1 + sgn * w.1 3)
        field_simp
        linear_combination hw1 + w.1 3 ^ 2 * hsgn
      have h1sq : 1 + sq3 (fun i : Fin 3 => w.1 i.castSucc / (1 + sgn * w.1 3)) =
          2 / (1 + sgn * w.1 3) := by rw [hsq]; field_simp; ring
      have h1msq : 1 - sq3 (fun i : Fin 3 => w.1 i.castSucc / (1 + sgn * w.1 3)) =
          2 * sgn * w.1 3 / (1 + sgn * w.1 3) := by rw [hsq]; field_simp; ring
      apply Subtype.ext
      ext k
      fin_cases k
      · change 2 * (w.1 0 / (1 + sgn * w.1 3)) /
            (1 + sq3 fun i : Fin 3 => w.1 i.castSucc / (1 + sgn * w.1 3)) = w.1 0
        rw [h1sq]; field_simp
      · change 2 * (w.1 1 / (1 + sgn * w.1 3)) /
            (1 + sq3 fun i : Fin 3 => w.1 i.castSucc / (1 + sgn * w.1 3)) = w.1 1
        rw [h1sq]; field_simp
      · change 2 * (w.1 2 / (1 + sgn * w.1 3)) /
            (1 + sq3 fun i : Fin 3 => w.1 i.castSucc / (1 + sgn * w.1 3)) = w.1 2
        rw [h1sq]; field_simp
      · change sgn * (1 - sq3 fun i : Fin 3 => w.1 i.castSucc / (1 + sgn * w.1 3)) /
            (1 + sq3 fun i : Fin 3 => w.1 i.castSucc / (1 + sgn * w.1 3)) = w.1 3
        rw [h1msq, h1sq]; field_simp; linear_combination w.1 3 * hsgn
    right_inv' := fun y _ => by
      have hne : 1 + sq3 y ≠ 0 := (q3_p y).ne'; have hsgn : sgn ^ 2 = 1 := by cases b <;> simp [sgn]
      have hden : 1 + sgn * (sgn * (1 - sq3 y) / (1 + sq3 y)) = 2 / (1 + sq3 y) := by
        field_simp; linear_combination (1 - sq3 y) * hsgn
      ext i
      fin_cases i
      · change (2 * y 0 / (1 + sq3 y)) / (1 + sgn * (sgn * (1 - sq3 y) / (1 + sq3 y))) = y 0
        rw [hden]; field_simp
      · change (2 * y 1 / (1 + sq3 y)) / (1 + sgn * (sgn * (1 - sq3 y) / (1 + sq3 y))) = y 1
        rw [hden]; field_simp
      · change (2 * y 2 / (1 + sq3 y)) / (1 + sgn * (sgn * (1 - sq3 y) / (1 + sq3 y))) = y 2
        rw [hden]; field_simp
    open_source := isOpen_ne_fun (continuous_const.add (continuous_const.mul
        ((continuous_apply (3 : Fin 4)).comp
          (continuous_subtype_val : Continuous (Subtype.val : S3 → Fin 4 → ℝ)))))
      continuous_const
    open_target := isOpen_univ
    continuousOn_toFun := by
      rw [continuousOn_pi]; intro i
      exact ContinuousOn.div (((continuous_apply i.castSucc).comp
          (continuous_subtype_val : Continuous (Subtype.val : S3 → Fin 4 → ℝ))).continuousOn)
        ((continuous_const.add (continuous_const.mul ((continuous_apply (3 : Fin 4)).comp
            (continuous_subtype_val : Continuous (Subtype.val : S3 → Fin 4 → ℝ))))).continuousOn)
        (fun _ hw => hw)
    continuousOn_invFun := by
      refine Continuous.continuousOn (Continuous.subtype_mk (continuous_pi fun k => ?_) _)
      by_cases h : k.1 < 3
      · simp only [h, ↓reduceDIte]; unfold sq3
        exact Continuous.div (by fun_prop) (by fun_prop) (fun y => (q3_p y).ne')
      · simp only [h, ↓reduceDIte]; unfold sq3
        exact Continuous.div (by fun_prop) (by fun_prop) (fun y => (q3_p y).ne') }
private instance : ConnectedSpace S3 := by
  refine @ConnectedSpace.mk S3 _ ⟨?_⟩ ⟨(sSt true).symm 0⟩
  have hc : ∀ b : Bool, IsConnected (Set.range (sSt b).symm) := fun b => by
    rw [← Set.image_univ]; exact isConnected_univ.image _ (sSt b).continuousOn_invFun
  have hunion : (Set.univ : Set S3) =
      Set.range (sSt true).symm ∪ Set.range (sSt false).symm := by
    ext w
    simp only [Set.mem_univ, Set.mem_union, Set.mem_range, true_iff]
    by_cases hw : 0 ≤ w.1 3
    · left
      refine ⟨sSt true w, (sSt true).left_inv ?_⟩
      change 1 + (1 : ℝ) * w.1 3 ≠ 0; linarith
    · right
      refine ⟨sSt false w, (sSt false).left_inv ?_⟩
      change 1 + (-1 : ℝ) * w.1 3 ≠ 0; linarith
  have hinter : (Set.range (sSt true).symm ∩ Set.range (sSt false).symm).Nonempty := by
    let e0 : Fin 3 → ℝ := fun i => if i = 0 then 1 else 0
    have heq : (sSt true).symm e0 = (sSt false).symm e0 := by
      have hs : sq3 e0 = 1 := by simp [sq3, e0]
      apply Subtype.ext; ext k
      fin_cases k
      · change 2 * e0 0 / (1 + sq3 e0) = 2 * e0 0 / (1 + sq3 e0); rfl
      · change 2 * e0 1 / (1 + sq3 e0) = 2 * e0 1 / (1 + sq3 e0); rfl
      · change 2 * e0 2 / (1 + sq3 e0) = 2 * e0 2 / (1 + sq3 e0); rfl
      · change (1 : ℝ) * (1 - sq3 e0) / (1 + sq3 e0) = (-1 : ℝ) * (1 - sq3 e0) / (1 + sq3 e0)
        rw [hs]; norm_num
    exact ⟨(sSt true).symm e0, ⟨e0, rfl⟩, ⟨e0, heq.symm⟩⟩
  rw [hunion]; exact (hc true).isPreconnected.union' hinter (hc false).isPreconnected
private lemma sphStereo_transition (b : Bool) {y : Fin 3 → ℝ} (hy : y ≠ 0) :
    sSt (!b) ((sSt b).symm y) = fun i => y i / sq3 y := by
  have hs_ne : sq3 y ≠ 0 := fun h => hy ((sq3_eq_zero_iff y).mp h)
  have hne : 1 + sq3 y ≠ 0 := (q3_p y).ne'
  have hden : (1 : ℝ) + (if !b then 1 else -1) *
      ((if b then 1 else -1) * (1 - sq3 y) / (1 + sq3 y)) = 2 * sq3 y / (1 + sq3 y) := by
    cases b <;> simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true] <;>
      field_simp <;> ring1
  ext i
  fin_cases i
  · change (2 * y 0 / (1 + sq3 y)) / ((1 : ℝ) + (if !b then 1 else -1) *
      ((if b then 1 else -1) * (1 - sq3 y) / (1 + sq3 y))) = y 0 / sq3 y
    rw [hden]; field_simp
  · change (2 * y 1 / (1 + sq3 y)) / ((1 : ℝ) + (if !b then 1 else -1) *
      ((if b then 1 else -1) * (1 - sq3 y) / (1 + sq3 y))) = y 1 / sq3 y
    rw [hden]; field_simp
  · change (2 * y 2 / (1 + sq3 y)) / ((1 : ℝ) + (if !b then 1 else -1) *
      ((if b then 1 else -1) * (1 - sq3 y) / (1 + sq3 y))) = y 2 / sq3 y
    rw [hden]; field_simp
private lemma sphStereo_mem_other (b : Bool) (y : Fin 3 → ℝ) :
    (sSt b).symm y ∈ (sSt (!b)).source ↔ y ≠ 0 := by
  have hne : 1 + sq3 y ≠ 0 := (q3_p y).ne'
  have hval : (1 : ℝ) + (if !b then 1 else -1) *
      ((if b then 1 else -1) * (1 - sq3 y) / (1 + sq3 y)) = 2 * sq3 y / (1 + sq3 y) := by
    cases b <;> simp <;> field_simp <;> ring1
  change (1 : ℝ) + (if !b then 1 else -1) *
      ((if b then 1 else -1) * (1 - sq3 y) / (1 + sq3 y)) ≠ 0 ↔ y ≠ 0
  rw [hval, div_ne_zero_iff]
  simp [hne, sq3_eq_zero_iff]
private noncomputable def solAct (m : ℕ) (g : ℤ × ℤ × ℤ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x.1 + (g.1 : ℝ), exp ((g.1 : ℝ) * lam m) * x.2.1 + (lVc m g.2.1 g.2.2).1,
    exp (-((g.1 : ℝ) * lam m)) * x.2.2 + (lVc m g.2.1 g.2.2).2)
private lemma diag_latVec_zpow_all (m : ℕ) (k p q : ℤ) : ∃ p' q' : ℤ,
      (exp ((k : ℝ) * lam m) * (lVc m p q).1,
        exp (-((k : ℝ) * lam m)) * (lVc m p q).2) = lVc m p' q' := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hl : lam 0 = 0 := by
      have hp : phi 0 = 1 := by
        unfold phi
        have hs : √(4 : ℝ) = 2 := by
          rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
        norm_num [hs]
      simp [lam, hp]
    exact ⟨p, q, by simp [hl]⟩
  · exact diag_latVec_zpow hm k p q
private lemma solAct_id (m : ℕ) (x : ℝ × ℝ × ℝ) : solAct m (0, 0, 0) x = x := by
  rcases x with ⟨a, b, c⟩
  simp [solAct, lVc, lLn]
private lemma solAct_comp (m : ℕ) (g1 g2 : ℤ × ℤ × ℤ) :
    ∃ g3 : ℤ × ℤ × ℤ, ∀ y, solAct m g1 (solAct m g2 y) = solAct m g3 y := by
  rcases diag_latVec_zpow_all m g1.1 g2.2.1 g2.2.2 with ⟨p', q', hpq⟩
  refine ⟨(g2.1 + g1.1, p' + g1.2.1, q' + g1.2.2), fun y => ?_⟩
  have h1 : exp ((g1.1 : ℝ) * lam m) * (lVc m g2.2.1 g2.2.2).1 = (lVc m p' q').1 :=
    congrArg Prod.fst hpq
  have h2 : exp (-((g1.1 : ℝ) * lam m)) * (lVc m g2.2.1 g2.2.2).2 = (lVc m p' q').2 :=
    congrArg Prod.snd hpq
  have hv1 : (lVc m (p' + g1.2.1) (q' + g1.2.2)).1 =
      (lVc m p' q').1 + (lVc m g1.2.1 g1.2.2).1 := by
    simp only [lVc, Int.cast_add]; exact congrArg Prod.fst (latLin_add m _ _ _ _)
  have hv2 : (lVc m (p' + g1.2.1) (q' + g1.2.2)).2 =
      (lVc m p' q').2 + (lVc m g1.2.1 g1.2.2).2 := by
    simp only [lVc, Int.cast_add]; exact congrArg Prod.snd (latLin_add m _ _ _ _)
  ext
  · simp only [solAct, Int.cast_add]; ring
  · simp only [solAct, Int.cast_add, add_mul, exp_add, hv1, ← h1]; ring
  · simp only [solAct, Int.cast_add, hv2, ← h2]
    rw [show -(((g2.1 : ℝ) + (g1.1 : ℝ)) * lam m) =
      (-((g1.1 : ℝ) * lam m)) + (-((g2.1 : ℝ) * lam m)) by ring, exp_add]
    ring
private lemma solAct_inv (m : ℕ) (g : ℤ × ℤ × ℤ) :
    ∃ g' : ℤ × ℤ × ℤ, ∀ y, solAct m g' (solAct m g y) = y := by
  rcases diag_latVec_zpow_all m (-g.1) (-g.2.1) (-g.2.2) with ⟨p', q', hpq⟩
  refine ⟨(-g.1, p', q'), fun y => ?_⟩
  have hn := latLin_neg m (g.2.1 : ℝ) (g.2.2 : ℝ)
  have h1 : (lVc m p' q').1 =
      -(exp (-((g.1 : ℝ) * lam m)) * (lVc m g.2.1 g.2.2).1) := by
    have := (congrArg Prod.fst hpq).symm
    simp only [lVc, Int.cast_neg, hn, mul_neg, neg_mul] at this; exact this
  have h2 : (lVc m p' q').2 =
      -(exp ((g.1 : ℝ) * lam m) * (lVc m g.2.1 g.2.2).2) := by
    have := (congrArg Prod.snd hpq).symm
    simp only [lVc, Int.cast_neg, hn, mul_neg, neg_mul, neg_neg] at this; exact this
  ext
  · simp [solAct]
  · simp only [solAct, Int.cast_neg, neg_mul, h1]
    rw [mul_add, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul, add_neg_cancel_right]
  · simp only [solAct, Int.cast_neg, neg_mul, neg_neg, h2]
    rw [mul_add, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul, add_neg_cancel_right]
private def sRl (m : ℕ) : Setoid (ℝ × ℝ × ℝ) where
  r x y := ∃ g : ℤ × ℤ × ℤ, solAct m g x = y
  iseqv :=
    { refl := fun x => ⟨(0, 0, 0), solAct_id m x⟩
      symm := fun ⟨g, hg⟩ => by
        rcases solAct_inv m g with ⟨g', hg'⟩; exact ⟨g', by rw [← hg, hg']⟩
      trans := fun ⟨g1, h1⟩ ⟨g2, h2⟩ => by
        rcases solAct_comp m g2 g1 with ⟨g3, h3⟩
        exact ⟨g3, by rw [← h3, h1, h2]⟩ }
private def SM (m : ℕ) : Type := Quotient (sRl m)
private instance (m : ℕ) : TopologicalSpace (SM m) := instTopologicalSpaceQuotient
private def sMk (m : ℕ) : ℝ × ℝ × ℝ → SM m := Quotient.mk (sRl m)
private lemma oqm_s (m : ℕ) : IsOpenQuotientMap (sMk m) := by
  refine ⟨Quotient.mk_surjective, continuous_quot_mk, fun U hU => ?_⟩
  have hpre : sMk m ⁻¹' (sMk m '' U) = ⋃ g : ℤ × ℤ × ℤ, solAct m g ⁻¹' U := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨y, hy, hxy⟩; rcases Quotient.exact hxy.symm with ⟨g, rfl⟩; exact ⟨g, hy⟩
    · rintro ⟨g, hg⟩; exact ⟨solAct m g x, hg, (Quotient.sound (s := sRl m) ⟨g, rfl⟩).symm⟩
  change IsOpen (sMk m ⁻¹' (sMk m '' U)); rw [hpre]
  exact isOpen_iUnion fun g => hU.preimage (by unfold solAct; fun_prop)
private instance (m : ℕ) : ConnectedSpace (SM m) := by
  refine @ConnectedSpace.mk (SM m) _ ⟨?_⟩ ⟨sMk m (0, 0, 0)⟩
  rw [← Set.range_eq_univ.mpr (oqm_s m).surjective]; exact isPreconnected_range (oqm_s m).continuous
private instance (m : ℕ) : SecondCountableTopology (SM m) := by
  let B := TopologicalSpace.countableBasis (ℝ × ℝ × ℝ)
  refine ⟨⟨(fun U => sMk m '' U) '' B,
    (TopologicalSpace.countable_countableBasis (ℝ × ℝ × ℝ)).image _, ?_⟩⟩
  refine (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_).eq_generateFrom
  · rintro _ ⟨U, hUB, rfl⟩
    exact (oqm_s m).isOpenMap U (TopologicalSpace.isOpen_of_mem_countableBasis hUB)
  · intro q W hqW hW; rcases Quotient.exists_rep q with ⟨x, rfl⟩; have hx : x ∈ sMk m ⁻¹' W := hqW
    have ho : IsOpen (sMk m ⁻¹' W) := hW.preimage (oqm_s m).continuous
    rcases (TopologicalSpace.isBasis_countableBasis (ℝ × ℝ × ℝ)).exists_subset_of_mem_open hx ho
      with ⟨U, hUB, hxU, hUW⟩
    exact ⟨sMk m '' U, ⟨U, hUB, rfl⟩, ⟨x, hxU, rfl⟩, Set.image_subset_iff.mpr hUW⟩
private instance (m : ℕ) : CompactSpace (SM m) := by
  rw [← isCompact_univ_iff]; let K : Set (ℝ × ℝ × ℝ) := Set.Icc 0 1 ×ˢ (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
  let f : ℝ × ℝ × ℝ → SM m := fun z =>
    sMk m (z.1, (lLn m z.2.1 z.2.2).1, (lLn m z.2.1 z.2.2).2)
  have hf : Continuous f := (oqm_s m).continuous.comp (by unfold lLn; fun_prop)
  have hcov : (Set.univ : Set (SM m)) = f '' K := by
    ext q
    simp only [Set.mem_univ, Set.mem_image, true_iff]; rcases Quotient.exists_rep q with ⟨x, rfl⟩
    let k : ℤ := -Int.floor x.1; let x1 : ℝ := exp ((k : ℝ) * lam m) * x.2.1
    let x2 : ℝ := exp (-((k : ℝ) * lam m)) * x.2.2; let uv := lIv m (x1, x2)
    let p1 : ℤ := -Int.floor uv.1; let q1 : ℤ := -Int.floor uv.2
    refine ⟨(x.1 + (k : ℝ), uv.1 + (p1 : ℝ), uv.2 + (q1 : ℝ)), ?_, ?_⟩
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [k, p1, q1, Int.cast_neg]
      · linarith [Int.floor_le x.1]
      · linarith [Int.lt_floor_add_one x.1]
      · linarith [Int.floor_le uv.1]
      · linarith [Int.lt_floor_add_one uv.1]
      · linarith [Int.floor_le uv.2]
      · linarith [Int.lt_floor_add_one uv.2]
    · have hl := latLin_add m uv.1 uv.2 (p1 : ℝ) (q1 : ℝ)
      have hli : lLn m uv.1 uv.2 = (x1, x2) := latLin_latInv m (x1, x2)
      have hfst : (lLn m (uv.1 + (p1 : ℝ)) (uv.2 + (q1 : ℝ))).1 =
          x1 + (lVc m p1 q1).1 := by
        rw [hl, hli]; rfl
      have hsnd : (lLn m (uv.1 + (p1 : ℝ)) (uv.2 + (q1 : ℝ))).2 =
          x2 + (lVc m p1 q1).2 := by
        rw [hl, hli]; rfl
      change sMk m (x.1 + (k : ℝ), (lLn m (uv.1 + (p1 : ℝ)) (uv.2 + (q1 : ℝ))).1,
        (lLn m (uv.1 + (p1 : ℝ)) (uv.2 + (q1 : ℝ))).2) = sMk m x
      rw [hfst, hsnd]; exact (Quotient.sound (s := sRl m) ⟨(k, p1, q1), rfl⟩).symm
  rw [hcov]; exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image hf
private def sBl (b : ℝ × ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ × ℝ) :=
  { x | |x.1 - b.1| < r ∧ (x.2.1 - b.2.1) ^ 2 + (x.2.2 - b.2.2) ^ 2 < r ^ 2 }
private lemma isOpen_solBall (b : ℝ × ℝ × ℝ) (r : ℝ) : IsOpen (sBl b r) :=
  (isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const).inter
    (isOpen_lt ((((continuous_fst.comp continuous_snd).sub continuous_const).pow 2).add
        (((continuous_snd.comp continuous_snd).sub continuous_const).pow 2))
      continuous_const)
private lemma mem_solBall_self (b : ℝ × ℝ × ℝ) {r : ℝ} (hr : 0 < r) : b ∈ sBl b r := by
  simp [sBl, hr]
private lemma solAct_eq_id_of_solBall (m : ℕ) (b : ℝ × ℝ × ℝ) {x y : ℝ × ℝ × ℝ}
    (hx : x ∈ sBl b (1 / 2)) (hy : y ∈ sBl b (1 / 2))
    {g : ℤ × ℤ × ℤ} (hg : solAct m g x = y) : g = (0, 0, 0) := by
  have hk_abs : |(g.1 : ℝ)| < 1 := by
    have h1 : (g.1 : ℝ) = (y.1 - b.1) - (x.1 - b.1) := by
      have := congrArg Prod.fst hg; simp only [solAct] at this; linarith
    rw [h1, abs_lt]; have hx1 := abs_lt.mp hx.1; have hy1 := abs_lt.mp hy.1
    exact ⟨by linarith, by linarith⟩
  have hk : g.1 = 0 := by
    by_contra hne
    have : (1 : ℝ) ≤ |(g.1 : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    linarith
  have hpq : g.2.1 = 0 ∧ g.2.2 = 0 := by
    by_contra hne
    have hor : g.2.1 ≠ 0 ∨ g.2.2 ≠ 0 := by
      by_cases h1 : g.2.1 = 0
      · right; exact fun h2 => hne ⟨h1, h2⟩
      · left; exact h1
    have hge := latVec_norm_sq_ge_one m hor
    have hv1 : (lVc m g.2.1 g.2.2).1 = (y.2.1 - b.2.1) - (x.2.1 - b.2.1) := by
      have := congrArg (fun z => z.2.1) hg
      simp only [solAct, hk, Int.cast_zero, zero_mul, exp_zero, one_mul] at this; linarith
    have hv2 : (lVc m g.2.1 g.2.2).2 = (y.2.2 - b.2.2) - (x.2.2 - b.2.2) := by
      have := congrArg (fun z => z.2.2) hg
      simp only [solAct, hk, Int.cast_zero, zero_mul, neg_zero, exp_zero, one_mul] at this; linarith
    have hlt : (lVc m g.2.1 g.2.2).1 ^ 2 + (lVc m g.2.1 g.2.2).2 ^ 2 < 1 := by
      rw [hv1, hv2]
      nlinarith [hx.2, hy.2, sq_nonneg ((y.2.1 - b.2.1) + (x.2.1 - b.2.1)),
        sq_nonneg ((y.2.2 - b.2.2) + (x.2.2 - b.2.2))]
    linarith
  rcases g with ⟨g1, g2, g3⟩
  simp only at hk hpq
  rw [hk, hpq.1, hpq.2]
private lemma s_inj (m : ℕ) (b : ℝ × ℝ × ℝ) :
    Set.InjOn (sMk m) (sBl b (1 / 2)) := by
  intro x hx y hy hxy; rcases Quotient.exact hxy with ⟨g, rfl⟩
  have hg := solAct_eq_id_of_solBall m b hx hy rfl; rw [hg, solAct_id]
private instance (m : ℕ) : T2Space (SM m) := by
  refine ⟨fun q1 q2 hne => ?_⟩
  rcases Quotient.exists_rep q1 with ⟨x, rfl⟩; rcases Quotient.exists_rep q2 with ⟨y, rfl⟩
  by_cases hth : ∃ k : ℤ, y.1 - x.1 = (k : ℝ)
  · rcases hth with ⟨k, hk⟩; let x' := solAct m (k, 0, 0) x
    have hx'q : sMk m x' = sMk m x := (Quotient.sound (s := sRl m) ⟨(k, 0, 0), rfl⟩).symm
    have hx'1 : x'.1 = y.1 := by simp only [x', solAct]; linarith
    let d := lIv m (y.2.1 - x'.2.1, y.2.2 - x'.2.2); let p0 : ℤ := Int.floor (d.1 + 1 / 2)
    let q0 : ℤ := Int.floor (d.2 + 1 / 2)
    have hnot : (d.1 - (p0 : ℝ)) ^ 2 + (d.2 - (q0 : ℝ)) ^ 2 ≠ 0 := by
      intro h0
      have hd1 : d.1 = (p0 : ℝ) := by nlinarith [sq_nonneg (d.1 - p0), sq_nonneg (d.2 - q0)]
      have hd2 : d.2 = (q0 : ℝ) := by nlinarith [sq_nonneg (d.1 - p0), sq_nonneg (d.2 - q0)]
      have hl : (y.2.1 - x'.2.1, y.2.2 - x'.2.2) = lVc m p0 q0 := by
        have hli : lLn m d.1 d.2 = (y.2.1 - x'.2.1, y.2.2 - x'.2.2) := latLin_latInv m _
        have hdp : lLn m d.1 d.2 = lVc m p0 q0 := by
          change lLn m d.1 d.2 = lLn m (p0 : ℝ) (q0 : ℝ); rw [hd1, hd2]
        exact hli.symm.trans hdp
      have hact : solAct m (0, p0, q0) x' = y := by
        have h1 : (lVc m p0 q0).1 = y.2.1 - x'.2.1 := (congrArg Prod.fst hl).symm
        have h2 : (lVc m p0 q0).2 = y.2.2 - x'.2.2 := (congrArg Prod.snd hl).symm; ext
        · simp [solAct, hx'1]
        · simp [solAct, h1]
        · simp [solAct, h2]
      exact hne (hx'q.symm.trans (Quotient.sound (s := sRl m) ⟨(0, p0, q0), hact⟩))
    have hpos : 0 < (d.1 - (p0 : ℝ)) ^ 2 + (d.2 - (q0 : ℝ)) ^ 2 :=
      lt_of_le_of_ne (by positivity) hnot.symm
    let r : ℝ := min (1 / 3) (√((d.1 - (p0 : ℝ)) ^ 2 + (d.2 - (q0 : ℝ)) ^ 2) / 3)
    have hr : 0 < r := lt_min (by norm_num) (by positivity)
    refine ⟨sMk m '' sBl x' r, sMk m '' sBl y r, (oqm_s m).isOpenMap _ (isOpen_solBall x' r),
      (oqm_s m).isOpenMap _ (isOpen_solBall y r),
      ⟨x', mem_solBall_self x' hr, hx'q⟩, ⟨y, mem_solBall_self y hr, rfl⟩,
      Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩; rcases Quotient.exact huv.symm with ⟨g, rfl⟩
    have hr3 : r ≤ 1 / 3 := min_le_left _ _
    have hg1 : g.1 = 0 := by
      have habs : |(g.1 : ℝ)| < 1 := by
        have h1 : (g.1 : ℝ) = (solAct m g u).1 - y.1 + (x'.1 - u.1) := by
          simp only [solAct, hx'1]; ring
        rw [h1, abs_lt]; have hu1 := abs_lt.mp hu.1; have hv1 := abs_lt.mp hv.1
        exact ⟨by linarith, by linarith⟩
      by_contra hg0
      have : (1 : ℝ) ≤ |(g.1 : ℝ)| := by exact_mod_cast Int.one_le_abs hg0
      linarith
    have hclosest : (d.1 - (p0 : ℝ)) ^ 2 + (d.2 - (q0 : ℝ)) ^ 2 ≤
        (d.1 - (g.2.1 : ℝ)) ^ 2 + (d.2 - (g.2.2 : ℝ)) ^ 2 := by
      have hnear : ∀ (t : ℝ) (n : ℤ), (t - (Int.floor (t + 1 / 2) : ℝ)) ^ 2 ≤ (t - (n : ℝ)) ^ 2 :=
        fun t n => by
          let f0 := Int.floor (t + 1 / 2); have hf1 : (f0 : ℝ) ≤ t + 1 / 2 := Int.floor_le _
          have hf2 : t + 1 / 2 < (f0 : ℝ) + 1 := Int.lt_floor_add_one _
          by_cases hn : n = f0
          · rw [hn]
          · have hdist : (1 : ℝ) ≤ |(n : ℝ) - (f0 : ℝ)| := by
              exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hn)
            rcases le_or_gt (n : ℝ) (f0 : ℝ) with hle | hgt
            · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hdist; nlinarith
            · rw [abs_of_pos (sub_pos.mpr hgt)] at hdist; nlinarith
      exact add_le_add (hnear d.1 g.2.1) (hnear d.2 g.2.2)
    have hnorm_eq : (d.1 - (g.2.1 : ℝ)) ^ 2 + (d.2 - (g.2.2 : ℝ)) ^ 2 =
        ((y.2.1 - x'.2.1) - (lVc m g.2.1 g.2.2).1) ^ 2 +
          ((y.2.2 - x'.2.2) - (lVc m g.2.1 g.2.2).2) ^ 2 := by
      rw [← latLin_norm_sq m (d.1 - g.2.1) (d.2 - g.2.2)]
      have hsub : lLn m (d.1 - (g.2.1 : ℝ)) (d.2 - (g.2.2 : ℝ)) =
          ((y.2.1 - x'.2.1) - (lVc m g.2.1 g.2.2).1,
            (y.2.2 - x'.2.2) - (lVc m g.2.1 g.2.2).2) := by
        have hn := latLin_neg m (g.2.1 : ℝ) (g.2.2 : ℝ)
        have hli : lLn m d.1 d.2 = (y.2.1 - x'.2.1, y.2.2 - x'.2.2) := latLin_latInv m _
        have ha' : lLn m (d.1 + -(g.2.1 : ℝ)) (d.2 + -(g.2.2 : ℝ)) =
            ((lLn m d.1 d.2).1 + (lLn m (-(g.2.1 : ℝ)) (-(g.2.2 : ℝ))).1,
              (lLn m d.1 d.2).2 + (lLn m (-(g.2.1 : ℝ)) (-(g.2.2 : ℝ))).2) :=
          latLin_add m d.1 d.2 (-(g.2.1 : ℝ)) (-(g.2.2 : ℝ))
        rw [sub_eq_add_neg, sub_eq_add_neg, ha', hli, hn]
        rfl
      rw [hsub]
    have hsmall : ((y.2.1 - x'.2.1) - (lVc m g.2.1 g.2.2).1) ^ 2 +
        ((y.2.2 - x'.2.2) - (lVc m g.2.1 g.2.2).2) ^ 2 < 4 * r ^ 2 := by
      set a1 := u.2.1 - x'.2.1; set a2 := u.2.2 - x'.2.2; set b1 := (solAct m g u).2.1 - y.2.1
      set b2 := (solAct m g u).2.2 - y.2.2
      have he1 : (y.2.1 - x'.2.1) - (lVc m g.2.1 g.2.2).1 = a1 - b1 := by
        simp only [a1, b1, solAct, hg1, Int.cast_zero, zero_mul, exp_zero, one_mul]; ring
      have he2 : (y.2.2 - x'.2.2) - (lVc m g.2.1 g.2.2).2 = a2 - b2 := by
        simp only [a2, b2, solAct, hg1, Int.cast_zero, zero_mul, neg_zero, exp_zero, one_mul]; ring
      rw [he1, he2]; nlinarith [hu.2, hv.2, sq_nonneg (a1 + b1), sq_nonneg (a2 + b2)]
    have hr_sq : 9 * r ^ 2 ≤ (d.1 - (p0 : ℝ)) ^ 2 + (d.2 - (q0 : ℝ)) ^ 2 := by
      have hle : r ≤ √((d.1 - (p0 : ℝ)) ^ 2 + (d.2 - (q0 : ℝ)) ^ 2) / 3 := min_le_right _ _
      have := mul_self_le_mul_self hr.le hle
      rw [div_mul_div_comm, Real.mul_self_sqrt hpos.le] at this; linarith
    linarith [sq_pos_of_pos hr]
  · let k0 : ℤ := Int.floor (y.1 - x.1 + 1 / 2)
    have hne0 : |(y.1 - x.1) - (k0 : ℝ)| ≠ 0 :=
      abs_ne_zero.mpr (sub_ne_zero.mpr fun h => hth ⟨k0, h⟩)
    let r : ℝ := min (1 / 3) (|(y.1 - x.1) - (k0 : ℝ)| / 3)
    have hr : 0 < r := lt_min (by norm_num) (div_pos (lt_of_le_of_ne (abs_nonneg _) hne0.symm)
      (by norm_num))
    refine ⟨sMk m '' sBl x r, sMk m '' sBl y r, (oqm_s m).isOpenMap _ (isOpen_solBall x r),
      (oqm_s m).isOpenMap _ (isOpen_solBall y r),
      ⟨x, mem_solBall_self x hr, rfl⟩, ⟨y, mem_solBall_self y hr, rfl⟩,
      Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩; rcases Quotient.exact huv.symm with ⟨g, rfl⟩
    have hclosest : |(y.1 - x.1) - (k0 : ℝ)| ≤ |(y.1 - x.1) - (g.1 : ℝ)| := by
      have hf1 : (k0 : ℝ) ≤ y.1 - x.1 + 1 / 2 := Int.floor_le _
      have hf2 : y.1 - x.1 + 1 / 2 < (k0 : ℝ) + 1 := Int.lt_floor_add_one _
      by_cases hg : g.1 = k0
      · rw [hg]
      · have hd : (1 : ℝ) ≤ |(g.1 : ℝ) - (k0 : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hg)
        rcases abs_cases ((y.1 - x.1) - (k0 : ℝ)) with ⟨_, _⟩ <;>
          rcases abs_cases ((y.1 - x.1) - (g.1 : ℝ)) with ⟨_, _⟩ <;>
          rcases abs_cases ((g.1 : ℝ) - (k0 : ℝ)) with ⟨_, _⟩ <;> linarith
    have hlt : |(y.1 - x.1) - (g.1 : ℝ)| < 2 * r := by
      have heq : (y.1 - x.1) - (g.1 : ℝ) = (u.1 - x.1) - ((solAct m g u).1 - y.1) := by
        simp only [solAct]; ring
      rw [heq, abs_lt]; rcases abs_lt.mp hu.1 with ⟨_, _⟩; rcases abs_lt.mp hv.1 with ⟨_, _⟩
      exact ⟨by linarith, by linarith⟩
    have hr3 : 3 * r ≤ |(y.1 - x.1) - (k0 : ℝ)| := by
      linarith [show r ≤ |(y.1 - x.1) - (k0 : ℝ)| / 3 from min_le_right _ _]
    linarith
private noncomputable def sCh (m : ℕ) (b : ℝ × ℝ × ℝ) :
    OpenPartialHomeomorph (SM m) (ℝ × ℝ × ℝ) :=
  let U := sBl b (1 / 2); have inv : Set.InjOn (sMk m) U := s_inj m b
  have hfn : ∀ x ∈ U, Function.invFunOn (sMk m) U (sMk m x) = x := fun x hx =>
    inv (Function.invFunOn_mem ⟨x, hx, rfl⟩) hx (Function.invFunOn_eq ⟨x, hx, rfl⟩)
  { toFun := Function.invFunOn (sMk m) U
    invFun := sMk m
    source := sMk m '' U
    target := U
    map_source' := fun _ ⟨x, hx, hxq⟩ => by
      rw [← hxq, hfn x hx]; exact hx
    map_target' := fun x hx => ⟨x, hx, rfl⟩
    left_inv' := fun _ ⟨x, hx, hxq⟩ => by
      rw [← hxq, hfn x hx]
    right_inv' := fun x hx => hfn x hx
    open_source := (oqm_s m).isOpenMap U (isOpen_solBall b (1 / 2))
    open_target := isOpen_solBall b (1 / 2)
    continuousOn_toFun := by
      rw [continuousOn_open_iff ((oqm_s m).isOpenMap U (isOpen_solBall b (1 / 2)))]; intro V hV
      have heq : (sMk m '' U) ∩ Function.invFunOn (sMk m) U ⁻¹' V = sMk m '' (U ∩ V) := by
        ext q
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hqV⟩; have hxV : x ∈ V := (hfn x hx) ▸ hqV
          exact ⟨x, ⟨hx, hxV⟩, rfl⟩
        · rintro ⟨x, ⟨hx, hxV⟩, rfl⟩
          exact ⟨⟨x, hx, rfl⟩, by change Function.invFunOn (sMk m) U (sMk m x) ∈ V; rwa [hfn x hx]⟩
      rw [heq]; exact (oqm_s m).isOpenMap _ ((isOpen_solBall b (1 / 2)).inter hV)
    continuousOn_invFun := (oqm_s m).continuous.continuousOn }
private def Mf (m : ℕ) : Type := SM m × S3
private instance (m : ℕ) : TopologicalSpace (Mf m) := instTopologicalSpaceProd
private instance (m : ℕ) : CompactSpace (Mf m) := inferInstanceAs (CompactSpace (SM m × S3))
private instance (m : ℕ) : ConnectedSpace (Mf m) :=
  inferInstanceAs (ConnectedSpace (SM m × S3))
private instance (m : ℕ) : SecondCountableTopology (Mf m) :=
  inferInstanceAs (SecondCountableTopology (SM m × S3))
private instance (m : ℕ) : T2Space (Mf m) := inferInstanceAs (T2Space (SM m × S3))
private instance (m : ℕ) : T3Space (Mf m) := inferInstance
private noncomputable def pk6 (x : ℝ × ℝ × ℝ) (y : Fin 3 → ℝ) : Model 6 :=
  (EuclideanSpace.equiv (Fin 6) ℝ).symm fun i =>
    match i with
    | ⟨0, _⟩ => x.1
    | ⟨1, _⟩ => x.2.1
    | ⟨2, _⟩ => x.2.2
    | ⟨3, _⟩ => y 0
    | ⟨4, _⟩ => y 1
    | ⟨5, _⟩ => y 2
private def uSl (z : Model 6) : ℝ × ℝ × ℝ := (z 0, z 1, z 2)
private def uSp (z : Model 6) : Fin 3 → ℝ := fun i =>
    match i with
    | ⟨0, _⟩ => z 3
    | ⟨1, _⟩ => z 4
    | ⟨2, _⟩ => z 5
private noncomputable def model6Homeo : ((ℝ × ℝ × ℝ) × (Fin 3 → ℝ)) ≃ₜ Model 6 where
  toFun p := pk6 p.1 p.2
  invFun z := (uSl z, uSp z)
  left_inv := fun ⟨⟨_, _, _⟩, _⟩ => by
    apply Prod.ext
    · rfl
    · ext i; fin_cases i <;> rfl
  right_inv := fun z => by
    ext i; fin_cases i <;> rfl
  continuous_toFun := by
    refine (EuclideanSpace.equiv (Fin 6) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst.comp continuous_fst
    · exact continuous_fst.comp (continuous_snd.comp continuous_fst)
    · exact continuous_snd.comp (continuous_snd.comp continuous_fst)
    · exact (continuous_apply 0).comp continuous_snd
    · exact (continuous_apply 1).comp continuous_snd
    · exact (continuous_apply 2).comp continuous_snd
  continuous_invFun := by
    have hc : ∀ i : Fin 6, Continuous (fun z : Model 6 => z i) := fun i =>
      (epr i).continuous
    refine Continuous.prodMk (Continuous.prodMk (hc 0) (Continuous.prodMk (hc 1) (hc 2)))
      (continuous_pi fun j => ?_)
    fin_cases j
    · exact hc 3
    · exact hc 4
    · exact hc 5
private noncomputable def mCh (m : ℕ) (b : ℝ × ℝ × ℝ) (s : Bool) :
    OpenPartialHomeomorph (Mf m) (Model 6) :=
  ((sCh m b).prod (sSt s)).transHomeomorph model6Homeo
private lemma mCs (m : ℕ) (b : ℝ × ℝ × ℝ) (s : Bool) (z : Model 6) :
    (mCh m b s).symm z = (sMk m (uSl z), (sSt s).symm (uSp z)) := by
  rfl
private lemma mCt (m : ℕ) (b : ℝ × ℝ × ℝ) (s : Bool) :
    (mCh m b s).target = { z : Model 6 | uSl z ∈ sBl b (1 / 2) } := by
  ext z
  change (uSl z, uSp z) ∈ sBl b (1 / 2) ×ˢ Set.univ ↔ uSl z ∈ sBl b (1 / 2)
  simp
private noncomputable def sphHemisphere (w : S3) : Bool := if 0 ≤ w.1 3 then true else false
private noncomputable def prefChart (m : ℕ) (p : Mf m) :
    OpenPartialHomeomorph (Mf m) (Model 6) :=
  mCh m (Quotient.out p.1) (sphHemisphere p.2)
private noncomputable instance (m : ℕ) : ChartedSpace (Model 6) (Mf m) where
  atlas := { e | ∃ (b : ℝ × ℝ × ℝ) (s : Bool), e = mCh m b s }
  chartAt p := prefChart m p
  mem_chart_source p := by
    change p.1 ∈ (sCh m (Quotient.out p.1)).source ∧ p.2 ∈ (sSt (sphHemisphere p.2)).source
    refine ⟨⟨Quotient.out p.1, mem_solBall_self _ (by norm_num), Quotient.out_eq p.1⟩, ?_⟩
    unfold sphHemisphere
    by_cases h : 0 ≤ p.2.1 3
    · rw [if_pos h]; change 1 + (1 : ℝ) * p.2.1 3 ≠ 0; linarith
    · rw [if_neg h]; change 1 + (-1 : ℝ) * p.2.1 3 ≠ 0; linarith
  chart_mem_atlas p := ⟨Quotient.out p.1, sphHemisphere p.2, rfl⟩
private noncomputable def trM (m : ℕ) (g : ℤ × ℤ × ℤ) (flip : Bool) (z : Model 6) : Model 6 :=
  pk6 (solAct m g (uSl z)) (if flip then (fun i => uSp z i / sq3 (uSp z)) else uSp z)
private lemma ex_tM (m : ℕ) (b1 b2 : ℝ × ℝ × ℝ) (s1 s2 : Bool) {z : Model 6}
    (hz : z ∈ ((mCh m b1 s1).symm.trans (mCh m b2 s2)).source) :
    ∃ g : ℤ × ℤ × ℤ, (s1 ≠ s2 → uSp z ≠ 0) ∧ ∀ᶠ z' in nhds z,
        ((mCh m b1 s1).symm.trans (mCh m b2 s2)) z' =
          trM m g (s1 != s2) z' := by
  have hz1 : uSl z ∈ sBl b1 (1 / 2) := by
    have : z ∈ (mCh m b1 s1).target := hz.1
    rwa [mCt] at this
  have hmem2 : (sMk m (uSl z), (sSt s1).symm (uSp z)) ∈ (mCh m b2 s2).source := hz.2
  rcases hmem2.1 with ⟨w, hw, hwq⟩; rcases Quotient.exact hwq.symm with ⟨g, hg⟩
  have hsph_ne : s1 ≠ s2 → uSp z ≠ 0 := fun hne => by
    have hs2 : s2 = !s1 := by cases s1 <;> cases s2 <;> simp_all
    have hm : (sSt s1).symm (uSp z) ∈ (sSt (!s1)).source := hs2 ▸ hmem2.2
    exact (sphStereo_mem_other s1 (uSp z)).mp hm
  have hcont_act : Continuous (fun z' : Model 6 => solAct m g (uSl z')) := by
    have hc : ∀ i : Fin 6, Continuous (fun z' : Model 6 => z' i) := fun i =>
      (epr i).continuous
    have hu : Continuous uSl := Continuous.prodMk (hc 0) (Continuous.prodMk (hc 1) (hc 2))
    exact (show Continuous (solAct m g) by unfold solAct; fun_prop).comp hu
  have hev_sol : ∀ᶠ z' in nhds z, solAct m g (uSl z') ∈ sBl b2 (1 / 2) :=
    hcont_act.continuousAt.preimage_mem_nhds ((isOpen_solBall b2 (1 / 2)).mem_nhds (hg.symm ▸ hw))
  have hev_sph : ∀ᶠ z' in nhds z, s1 ≠ s2 → uSp z' ≠ 0 := by
    by_cases hne : s1 = s2
    · exact Eventually.of_forall fun _ h => absurd hne h
    · have hcu : Continuous uSp := continuous_pi fun j => by
        fin_cases j
        · exact (epr 3).continuous
        · exact (epr 4).continuous
        · exact (epr 5).continuous
      filter_upwards [hcu.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (hsph_ne hne))]
        with z' hz' _ using hz'
  refine ⟨g, hsph_ne, ?_⟩
  filter_upwards [hev_sol, hev_sph] with z' hz'sol hz'sph
  have hsol_eq : sCh m b2 (sMk m (uSl z')) = solAct m g (uSl z') := by
    have hq : sMk m (uSl z') = sMk m (solAct m g (uSl z')) := Quotient.sound (s := sRl m) ⟨g, rfl⟩
    rw [hq]; exact (sCh m b2).right_inv hz'sol
  have hsph_eq : sSt s2 ((sSt s1).symm (uSp z')) =
      (if (s1 != s2) then (fun i => uSp z' i / sq3 (uSp z')) else uSp z') := by
    by_cases hs : s1 = s2
    · subst hs; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact (sSt s1).right_inv (Set.mem_univ _)
    · have hs2 : s2 = !s1 := by cases s1 <;> cases s2 <;> simp_all
      have hbne : (s1 != s2) = true := bne_iff_ne.mpr hs; rw [hbne, hs2, if_pos rfl]
      exact sphStereo_transition s1 (hz'sph hs)
  change pk6 (sCh m b2 (sMk m (uSl z')))
    (sSt s2 ((sSt s1).symm (uSp z'))) = trM m g (s1 != s2) z'
  rw [hsol_eq, hsph_eq]
  rfl
private lemma contDiffAt_coord6 (i : Fin 6) (z : Model 6) :
    ContDiffAt ℝ ↑(⊤ : ℕ∞) (fun w : Model 6 => w i) z :=
  ((epr i).contDiff).contDiffAt
private lemma contDiffAt_transMap (m : ℕ) (g : ℤ × ℤ × ℤ) (flip : Bool) {z : Model 6}
    (hz : flip = true → uSp z ≠ 0) :
    ContDiffAt ℝ ↑(⊤ : ℕ∞) (trM m g flip) z := by
  have hpi : ContDiffAt ℝ ↑(⊤ : ℕ∞)
      (fun w : Model 6 => (EuclideanSpace.equiv (Fin 6) ℝ) (trM m g flip w)) z := by
    rw [contDiffAt_pi]; intro i; have hc := fun j : Fin 6 => contDiffAt_coord6 j z
    have hsq : ContDiffAt ℝ ↑(⊤ : ℕ∞) (fun w : Model 6 => sq3 (uSp w)) z := by
      change ContDiffAt ℝ _ (fun w : Model 6 => w 3 ^ 2 + w 4 ^ 2 + w 5 ^ 2) z
      exact (((hc 3).pow 2).add ((hc 4).pow 2)).add ((hc 5).pow 2)
    cases flip
    · fin_cases i
      · exact (hc 0).add contDiffAt_const
      · exact (contDiffAt_const.mul (hc 1)).add contDiffAt_const
      · exact (contDiffAt_const.mul (hc 2)).add contDiffAt_const
      · exact hc 3
      · exact hc 4
      · exact hc 5
    · have hne : sq3 (uSp z) ≠ 0 := fun h0 => hz rfl ((sq3_eq_zero_iff _).mp h0)
      fin_cases i
      · exact (hc 0).add contDiffAt_const
      · exact (contDiffAt_const.mul (hc 1)).add contDiffAt_const
      · exact (contDiffAt_const.mul (hc 2)).add contDiffAt_const
      · exact (hc 3).div hsq hne
      · exact (hc 4).div hsq hne
      · exact (hc 5).div hsq hne
  exact (EuclideanSpace.equiv (Fin 6) ℝ).symm.contDiff.contDiffAt.comp z hpi
private instance (m : ℕ) : HasGroupoid (Mf m)
      (contDiffGroupoid ↑(⊤ : ℕ∞) I6) := by
  refine ⟨fun {e1 e2} he1 he2 => ?_⟩
  rcases he1 with ⟨b1, s1, rfl⟩; rcases he2 with ⟨b2, s2, rfl⟩
  have hpair : ∀ (c1 c2 : ℝ × ℝ × ℝ) (t1 t2 : Bool), ContDiffOn ℝ ↑(⊤ : ℕ∞)
        ((mCh m c1 t1).symm.trans (mCh m c2 t2))
        ((mCh m c1 t1).symm.trans (mCh m c2 t2)).source := by
    intro c1 c2 t1 t2 z hz; rcases ex_tM m c1 c2 t1 t2 hz with ⟨g, hsph, hev⟩
    have hcd : ContDiffAt ℝ ↑(⊤ : ℕ∞) (trM m g (t1 != t2)) z :=
      contDiffAt_transMap m g (t1 != t2) (fun hb => hsph (bne_iff_ne.mp hb))
    exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]; refine ⟨?_, ?_⟩
  · change ContDiffOn ℝ ↑(⊤ : ℕ∞)
      ((mCh m b1 s1).symm.trans (mCh m b2 s2))
      (((mCh m b1 s1).symm.trans (mCh m b2 s2)).source ∩ Set.range id)
    rw [Set.range_id, Set.inter_univ]; exact hpair b1 b2 s1 s2
  · change ContDiffOn ℝ ↑(⊤ : ℕ∞)
      ((mCh m b2 s2).symm.trans (mCh m b1 s1))
      (((mCh m b2 s2).symm.trans (mCh m b1 s1)).source ∩ Set.range id)
    rw [Set.range_id, Set.inter_univ]; exact hpair b2 b1 s2 s1
private instance (m : ℕ) : IsManifold I6 ↑(⊤ : ℕ∞) (Mf m) :=
  { }
private noncomputable def dBs (m : ℕ) (z : Model 6) (i : Fin 6) : ℝ := match i with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => exp (-2 * lam m * z 0)
  | ⟨2, _⟩ => exp (2 * lam m * z 0)
  | ⟨3, _⟩ => 4 * radSq m / (1 + sq3 (uSp z)) ^ 2
  | ⟨4, _⟩ => 4 * radSq m / (1 + sq3 (uSp z)) ^ 2
  | ⟨5, _⟩ => 4 * radSq m / (1 + sq3 (uSp z)) ^ 2
private lemma dBp (m : ℕ) (z : Model 6) (i : Fin 6) : 0 < dBs m z i := by
  have hr := radSq_pos m; have hs := q3_p (uSp z)
  fin_cases i <;> simp only [dBs] <;> positivity
private lemma fd_tM (m : ℕ) {w : ℝ → ℝ} (hw_per : ∀ (θ : ℝ) (k : ℤ),
    w (θ + (k : ℝ)) = w θ) (g : ℤ × ℤ × ℤ) (flip : Bool) {z : Model 6}
    (hz : flip = true → uSp z ≠ 0) (u v : Model 6) :
    let z' := trM m g flip z; let D := fderiv ℝ (trM m g flip) z
    ∑ i : Fin 6, w (z' 0) * dBs m z' i * (D u i * D v i) =
      ∑ i : Fin 6, w (z 0) * dBs m z i * (u i * v i) := by
  intro _ _; have hwz : w ((trM m g flip z) 0) = w (z 0) := hw_per (z 0) g.1
  have hproj : ∀ (i : Fin 6) (x : Model 6), (epr i) x = x i := fun _ _ => rfl
  have hpi : ∀ i : Fin 6, HasFDerivAt (fun x : Model 6 => x i) (epr i) z :=
    fun i => (epr i).hasFDerivAt
  have hd_coord : ∀ (i : Fin 6) (L : Model 6 →L[ℝ] ℝ),
      HasFDerivAt (fun x : Model 6 => trM m g flip x i) L z →
      ∀ u0 : Model 6, fderiv ℝ (trM m g flip) z u0 i = L u0 := by
    intro i L hL u0
    have htd : DifferentiableAt ℝ (trM m g flip) z :=
      (contDiffAt_transMap m g flip hz).differentiableAt (by simp)
    have hcomp : HasFDerivAt (fun x : Model 6 => trM m g flip x i)
        ((epr i).comp (fderiv ℝ (trM m g flip) z)) z :=
      ((epr i).hasFDerivAt).comp z htd.hasFDerivAt
    have heq := hcomp.unique hL; exact congrArg (fun T : Model 6 →L[ℝ] ℝ => T u0) heq
  have hd0 : ∀ u0 : Model 6, fderiv ℝ (trM m g flip) z u0 0 = u0 0 :=
    hd_coord 0 (epr 0) ((hpi 0).add_const (g.1 : ℝ))
  have hd1 : ∀ u0 : Model 6, fderiv ℝ (trM m g flip) z u0 1 = exp ((g.1 : ℝ) * lam m) * u0 1 :=
    hd_coord 1 (exp ((g.1 : ℝ) * lam m) • EuclideanSpace.proj 1)
      (((hpi 1).const_mul (exp ((g.1 : ℝ) * lam m))).add_const _)
  have hd2 : ∀ u0 : Model 6, fderiv ℝ (trM m g flip) z u0 2 = exp (-((g.1 : ℝ) * lam m)) * u0 2 :=
    hd_coord 2 (exp (-((g.1 : ℝ) * lam m)) • EuclideanSpace.proj 2)
      (((hpi 2).const_mul (exp (-((g.1 : ℝ) * lam m)))).add_const _)
  have hsol_sum : dBs m (trM m g flip z) 0 * (fderiv ℝ (trM m g flip) z u 0 *
          fderiv ℝ (trM m g flip) z v 0) +
        dBs m (trM m g flip z) 1 * (fderiv ℝ (trM m g flip) z u 1 * fderiv ℝ (trM m g flip) z v 1) +
        dBs m (trM m g flip z) 2 * (fderiv ℝ (trM m g flip) z u 2 * fderiv ℝ (trM m g flip) z v 2) =
      dBs m z 0 * (u 0 * v 0) + dBs m z 1 * (u 1 * v 1) +
        dBs m z 2 * (u 2 * v 2) := by
    have hz0 : trM m g flip z 0 = z 0 + (g.1 : ℝ) := rfl; simp only [dBs, hz0, hd0, hd1, hd2]
    have he1 : exp (-2 * lam m * (z 0 + (g.1 : ℝ))) *
        (exp ((g.1 : ℝ) * lam m) * u 1 * (exp ((g.1 : ℝ) * lam m) * v 1)) =
        exp (-2 * lam m * z 0) * (u 1 * v 1) := by
      have : exp (-2 * lam m * (z 0 + (g.1 : ℝ))) * exp ((g.1 : ℝ) * lam m) *
          exp ((g.1 : ℝ) * lam m) = exp (-2 * lam m * z 0) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      linear_combination (u 1 * v 1) * this
    have he2 : exp (2 * lam m * (z 0 + (g.1 : ℝ))) *
        (exp (-((g.1 : ℝ) * lam m)) * u 2 * (exp (-((g.1 : ℝ) * lam m)) * v 2)) =
        exp (2 * lam m * z 0) * (u 2 * v 2) := by
      have : exp (2 * lam m * (z 0 + (g.1 : ℝ))) * exp (-((g.1 : ℝ) * lam m)) *
          exp (-((g.1 : ℝ) * lam m)) = exp (2 * lam m * z 0) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      linear_combination (u 2 * v 2) * this
    rw [he1, he2]
  have hsph_sum : dBs m (trM m g flip z) 3 *
        (fderiv ℝ (trM m g flip) z u 3 * fderiv ℝ (trM m g flip) z v 3 +
          fderiv ℝ (trM m g flip) z u 4 * fderiv ℝ (trM m g flip) z v 4 +
          fderiv ℝ (trM m g flip) z u 5 * fderiv ℝ (trM m g flip) z v 5) =
      dBs m z 3 * (u 3 * v 3 + u 4 * v 4 + u 5 * v 5) := by
    cases flip
    · have hd3 : ∀ u0 : Model 6, fderiv ℝ (trM m g false) z u0 3 = u0 3 :=
        hd_coord 3 (epr 3) (hpi 3)
      have hd4 : ∀ u0 : Model 6, fderiv ℝ (trM m g false) z u0 4 = u0 4 :=
        hd_coord 4 (epr 4) (hpi 4)
      have hd5 : ∀ u0 : Model 6, fderiv ℝ (trM m g false) z u0 5 = u0 5 :=
        hd_coord 5 (epr 5) (hpi 5)
      have hsq_eq : sq3 (uSp (trM m g false z)) = sq3 (uSp z) := rfl
      simp only [dBs, hsq_eq, hd3, hd4, hd5]
    · set S : ℝ := z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2; have hSeq : sq3 (uSp z) = S := rfl
      have hSpos : 0 < S := lt_of_le_of_ne (by positivity)
        (fun h => hz rfl ((sq3_eq_zero_iff _).mp (hSeq.trans h.symm)))
      have hSne : S ≠ 0 := hSpos.ne'
      let dS : Model 6 →L[ℝ] ℝ :=
        (2 * z 3) • EuclideanSpace.proj 3 + (2 * z 4) • EuclideanSpace.proj 4 +
          (2 * z 5) • EuclideanSpace.proj 5
      have hsq_d : HasFDerivAt (fun x : Model 6 => x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2) dS z := by
        have hsqi : ∀ i : Fin 6, HasFDerivAt (fun x : Model 6 => x i ^ 2)
            ((2 * z i) • (epr i)) z := fun i => by
          have hm : HasFDerivAt (fun x : Model 6 => x i * x i) (z i • (epr i) + z i • (epr i)) z :=
            (hpi i).mul (hpi i)
          have hL : z i • (epr i) + z i • (epr i) =
              (2 * z i) • (epr i) := by
            ext x; simp [hproj]; ring
          simpa only [sq] using (hL ▸ hm)
        exact ((hsqi 3).add (hsqi 4)).add (hsqi 5)
      have hinv_d : HasFDerivAt (fun x : Model 6 => (x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2)⁻¹)
          (-(S ^ 2)⁻¹ • dS) z := by
        have hc := (hasDerivAt_inv hSne).comp_hasFDerivAt z hsq_d
        have hL : smulRight dS (-(S ^ 2)⁻¹) = -(S ^ 2)⁻¹ • dS := by ext x; simp [mul_comm]
        exact hL ▸ hc
      have hd_inv : ∀ (i : Fin 6),
          (∀ x : Model 6, trM m g true x i = x i * (x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2)⁻¹) →
          ∀ u0 : Model 6, fderiv ℝ (trM m g true) z u0 i =
            (u0 i * S - z i * (2 * z 3 * u0 3 + 2 * z 4 * u0 4 + 2 * z 5 * u0 5)) / S ^ 2 := by
        intro i hfun u0
        have hq : HasFDerivAt (fun x : Model 6 => x i * (x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2)⁻¹)
            (z i • (-(S ^ 2)⁻¹ • dS) + S⁻¹ • EuclideanSpace.proj i) z :=
          (hpi i).mul hinv_d
        have hq' : HasFDerivAt (fun x : Model 6 => trM m g true x i)
            (z i • (-(S ^ 2)⁻¹ • dS) + S⁻¹ • EuclideanSpace.proj i) z := by
          simpa only [funext hfun] using hq
        rw [hd_coord i _ hq' u0]; simp only [dS, add_apply, smul_apply, hproj, smul_eq_mul]
        field_simp; ring
      have hd3 := hd_inv 3 (fun _ => div_eq_mul_inv _ _)
      have hd4 := hd_inv 4 (fun _ => div_eq_mul_inv _ _)
      have hd5 := hd_inv 5 (fun _ => div_eq_mul_inv _ _)
      have hsq_tr : sq3 (uSp (trM m g true z)) = S⁻¹ := by
        change (z 3 / S) ^ 2 + (z 4 / S) ^ 2 + (z 5 / S) ^ 2 = S⁻¹
        have hdef : z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2 = S := rfl; field_simp; linear_combination hdef
      have h1pos : 1 + S ≠ 0 := by linarith
      have h1ipos : 1 + S⁻¹ ≠ 0 := by positivity
      have hb3 : dBs m (trM m g true z) 3 = 4 * radSq m * S ^ 2 / (1 + S) ^ 2 := by
        simp only [dBs, hsq_tr]; field_simp; ring
      have hb3z : dBs m z 3 = 4 * radSq m / (1 + S) ^ 2 := rfl
      rw [hb3, hb3z, hd3 u, hd3 v, hd4 u, hd4 v, hd5 u, hd5 v]
      have hdef : z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2 = S := rfl; field_simp
      linear_combination 4 * radSq m *
        (4 * (z 3 * u 3 + z 4 * u 4 + z 5 * u 5) * (z 3 * v 3 + z 4 * v 4 + z 5 * v 5)) * hdef
  have h4 : dBs m (trM m g flip z) 4 = dBs m (trM m g flip z) 3 := rfl
  have h5 : dBs m (trM m g flip z) 5 = dBs m (trM m g flip z) 3 := rfl
  have h4z : dBs m z 4 = dBs m z 3 := rfl; have h5z : dBs m z 5 = dBs m z 3 := rfl
  rw [Fin.sum_univ_six, Fin.sum_univ_six]
  change w (trM m g flip z 0) * dBs m (trM m g flip z) 0 *
        (fderiv ℝ (trM m g flip) z u 0 * fderiv ℝ (trM m g flip) z v 0) +
      w (trM m g flip z 0) * dBs m (trM m g flip z) 1 *
        (fderiv ℝ (trM m g flip) z u 1 * fderiv ℝ (trM m g flip) z v 1) +
      w (trM m g flip z 0) * dBs m (trM m g flip z) 2 *
        (fderiv ℝ (trM m g flip) z u 2 * fderiv ℝ (trM m g flip) z v 2) +
      w (trM m g flip z 0) * dBs m (trM m g flip z) 3 *
        (fderiv ℝ (trM m g flip) z u 3 * fderiv ℝ (trM m g flip) z v 3) +
      w (trM m g flip z 0) * dBs m (trM m g flip z) 4 *
        (fderiv ℝ (trM m g flip) z u 4 * fderiv ℝ (trM m g flip) z v 4) +
      w (trM m g flip z 0) * dBs m (trM m g flip z) 5 *
        (fderiv ℝ (trM m g flip) z u 5 * fderiv ℝ (trM m g flip) z v 5) = _
  rw [hwz, h4, h5, h4z, h5z]; linear_combination w (z 0) * hsol_sum + w (z 0) * hsph_sum
private noncomputable def bDg (m : ℕ) (w : ℝ → ℝ) (z : Model 6) : Model 6 →L[ℝ] Model 6 →L[ℝ] ℝ :=
  ∑ i : Fin 6, (w (z 0) * dBs m z i) • (epr i).smulRight (epr i)
private lemma diagBilin_apply (m : ℕ) (w : ℝ → ℝ) (z u v : Model 6) :
    bDg m w z u v = ∑ i : Fin 6, w (z 0) * dBs m z i * (u i * v i) := by
  have hproj : ∀ (i : Fin 6) (x : Model 6), (epr i) x = x i := fun _ _ => rfl
  simp only [bDg, _root_.sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hproj,
    smul_eq_mul,
    mul_assoc]
private noncomputable def tBl (m : ℕ) (w : ℝ → ℝ) (p : Mf m) : TangentSpace I6 p →L[ℝ]
      TangentSpace I6 p →L[ℝ] ℝ :=
  bDg m w (chartAt (Model 6) p p)
private noncomputable def mkD (m : ℕ) (w : ℝ → ℝ) (hw_smooth : ContDiff ℝ ↑(⊤ : ℕ∞) w)
    (hw_per : ∀ θ, w (θ + 1) = w θ)
    (hw_pos : ∀ θ, 0 < w θ) : SmoothMetric 6 (Mf m) :=
  have hw_zper : ∀ (θ : ℝ) (k : ℤ), w (θ + (k : ℝ)) = w θ := fun θ k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      push_cast; have harg : θ + ((n : ℝ) + 1) = (θ + (n : ℝ)) + 1 := by ring
      rw [harg, hw_per]; simpa using ih
    | pred n ih =>
      push_cast; have harg : θ + (-(n : ℝ) - 1) + 1 = θ + (-(n : ℝ)) := by ring
      rw [← hw_per (θ + (-(n : ℝ) - 1)), harg]; simpa using ih
  { inner := tBl m w
    symm := fun p u v => by
      let um : Model 6 := u; let vm : Model 6 := v
      change bDg m w (chartAt (Model 6) p p) um vm = bDg m w (chartAt (Model 6) p p) vm um
      rw [diagBilin_apply, diagBilin_apply]; exact sum_congr rfl fun _ _ => by ring
    pos := fun p u hu => by
      let um : Model 6 := u; have hum : um ≠ 0 := hu
      change 0 < bDg m w (chartAt (Model 6) p p) um um; rw [diagBilin_apply]
      have hex : ∃ i : Fin 6, um i ≠ 0 := by
        by_contra hall
        apply hum; ext i
        by_contra hi; exact hall ⟨i, hi⟩
      rcases hex with ⟨i0, hi0⟩; refine Finset.sum_pos' (fun i _ => ?_) ⟨i0, mem_univ i0, ?_⟩
      · exact mul_nonneg (mul_pos (hw_pos _) (dBp m _ i)).le (mul_self_nonneg (um i))
      · exact mul_pos (mul_pos (hw_pos _) (dBp m _ i0)) (mul_self_pos.mpr hi0)
    isVonNBounded := fun p => by
      let z := chartAt (Model 6) p p
      let c : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 6 => w (z 0) * dBs m z i)
      have hc : 0 < c := (Finset.lt_inf'_iff _).mpr fun i _ => mul_pos (hw_pos _) (dBp m z i)
      have hsub : { u : Model 6 | bDg m w z u u < 1 } ⊆
          ball (0 : Model 6) (√(c⁻¹)) := by
        intro u hu
        have hu' : ∑ i : Fin 6, w (z 0) * dBs m z i * (u i * u i) < 1 := by rwa [← diagBilin_apply]
        rw [mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
        refine Real.sqrt_lt_sqrt (sum_nonneg fun i _ => sq_nonneg _) ?_
        have hsum : c * ∑ i : Fin 6, ‖u i‖ ^ 2 ≤
            ∑ i : Fin 6, w (z 0) * dBs m z i * (u i * u i) := by
          rw [mul_sum]; refine sum_le_sum fun i _ => ?_
          rw [norm_eq_abs, sq_abs, sq]
          exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (mem_univ i)) (mul_self_nonneg _)
        have hlt1 : (∑ i : Fin 6, ‖u i‖ ^ 2) * c < 1 := by
          rw [mul_comm]; exact lt_of_le_of_lt hsum hu'
        exact ((lt_div_iff₀ hc).mpr hlt1).trans_eq (one_div c)
      have hball := NormedSpace.isVonNBounded_ball ℝ (Model 6) (√(c⁻¹)); exact hball.subset hsub
    contMDiff := fun p0 => by
      let E : Mf m → Type := TangentSpace I6 (M := Mf m)
      let sSec : (x : Mf m) → E x →L[ℝ] E x →L[ℝ] ℝ := tBl m w
      refine (Bundle.contMDiffAt_section (IB := I6) (F := Model 6 →L[ℝ] Model 6 →L[ℝ] ℝ)
        (E := fun x : Mf m => E x →L[ℝ] E x →L[ℝ] ℝ) (s := sSec) p0).mpr ?_
      have hsrc : (chartAt (Model 6) p0).source ∈ nhds p0 := chart_source_mem_nhds (Model 6) p0
      have heq : EventuallyEq (nhds p0) (fun q => (trivializationAt (Model 6 →L[ℝ] Model 6 →L[ℝ] ℝ)
            (fun x : Mf m => E x →L[ℝ] E x →L[ℝ] ℝ) p0 ⟨q, sSec q⟩).2)
          (fun q => bDg m w (chartAt (Model 6) p0 q)) := by
        filter_upwards [hsrc] with q hq; let e0 := chartAt (Model 6) p0
        let eq := chartAt (Model 6) q
        have hmem : e0 q ∈ (e0.symm.trans eq).source := by
          refine ⟨e0.map_source hq, ?_⟩
          change e0.symm (e0 q) ∈ eq.source; rw [e0.left_inv hq]; exact mem_chart_source (Model 6) q
        rcases chart_mem_atlas (Model 6) p0 with ⟨b0, s0, hb0⟩
        rcases chart_mem_atlas (Model 6) q with ⟨bq, sq', hbq⟩
        have hmem' : e0 q ∈ ((mCh m b0 s0).symm.trans (mCh m bq sq')).source := by
          simpa only [e0, eq, hb0, hbq] using hmem
        rcases ex_tM m b0 bq s0 sq' hmem' with ⟨g, hsph, hev⟩
        have hf_eq : fderiv ℝ (e0.symm.trans eq) (e0 q) =
            fderiv ℝ (trM m g (s0 != sq')) (e0 q) := by
          have hev' : EventuallyEq (nhds (e0 q))
              (e0.symm.trans eq : Model 6 → Model 6) (trM m g (s0 != sq')) := by
            filter_upwards [hev] with z' hz'; simpa only [e0, eq, hb0, hbq] using hz'
          exact hev'.fderiv_eq
        have hz_eq : eq q = trM m g (s0 != sq') (e0 q) := by
          have hself := hev.self_of_nhds
          have h1 : ((mCh m b0 s0).symm.trans (mCh m bq sq')) (e0 q) = eq q := by
            simp only [← hb0, ← hbq, e0, eq, OpenPartialHomeomorph.trans_apply,
              (chartAt (Model 6) p0).left_inv hq]
          exact h1.symm.trans hself
        ext u v
        have hcoord : (trivializationAt (Model 6 →L[ℝ] Model 6 →L[ℝ] ℝ)
            (fun x : Mf m => E x →L[ℝ] E x →L[ℝ] ℝ) p0 ⟨q, sSec q⟩).2 u v =
            bDg m w (eq q) (fderiv ℝ (e0.symm.trans eq) (e0 q) u)
              (fderiv ℝ (e0.symm.trans eq) (e0 q) v) := by
          have hsymm : ∀ x0 : Model 6, ((trivializationAt (Model 6) E p0).symmL ℝ q x0 : Model 6) =
                fderiv ℝ (e0.symm.trans eq) (e0 q) x0 := fun x0 => by
            rw [TangentBundle.symmL_trivializationAt_eq_core hq, tangentBundleCore_coordChange]
            simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
            rfl
          have hqbase : q ∈ (trivializationAt (Model 6 →L[ℝ] ℝ)
              (fun x : Mf m => E x →L[ℝ] ℝ) p0).baseSet := ⟨hq, Set.mem_univ q⟩
          have hqE : q ∈ (trivializationAt (Model 6) E p0).baseSet := hq
          have hsymm_eq : ∀ x0 : Model 6,
              ((trivializationAt (Model 6) E p0).continuousLinearEquivAt ℝ q hqE).symm x0 =
                (trivializationAt (Model 6) E p0).symmL ℝ q x0 := fun x0 => by
            rw [← Bundle.Trivialization.symm_continuousLinearEquivAt_eq
              (trivializationAt (Model 6) E p0) hqE]
          have h1 : (trivializationAt (Model 6 →L[ℝ] Model 6 →L[ℝ] ℝ)
              (fun x : Mf m => E x →L[ℝ] E x →L[ℝ] ℝ) p0 ⟨q, sSec q⟩).2 u =
              (trivializationAt (Model 6 →L[ℝ] ℝ)
                (fun x : Mf m => E x →L[ℝ] ℝ) p0).continuousLinearEquivAt ℝ q hqbase
                (sSec q ((trivializationAt (Model 6) E p0).symmL ℝ q u)) := by
            rw [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates_eq hqE hqbase]
            simp only [coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe, hsymm_eq u]
          rw [h1]; set lu : E q →L[ℝ] ℝ := sSec q ((trivializationAt (Model 6) E p0).symmL ℝ q u)
          have h2 : (trivializationAt (Model 6 →L[ℝ] ℝ)
              (fun x : Mf m => E x →L[ℝ] ℝ) p0).continuousLinearEquivAt ℝ q hqbase lu v =
              lu ((trivializationAt (Model 6) E p0).symmL ℝ q v) := by
            change (trivializationAt (Model 6 →L[ℝ] ℝ)
              (fun x : Mf m => E x →L[ℝ] ℝ) p0 ⟨q, lu⟩).2 v = _
            rw [hom_trivializationAt_apply,
              ContinuousLinearMap.inCoordinates_eq hqE (Set.mem_univ q)]
            simp only [coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe, hsymm_eq v]
            rfl
          rw [h2]
          change bDg m w (eq q) ((trivializationAt (Model 6) E p0).symmL ℝ q u)
            ((trivializationAt (Model 6) E p0).symmL ℝ q v) = _
          rw [hsymm u, hsymm v]
        rw [hcoord, hf_eq, hz_eq, diagBilin_apply, diagBilin_apply]
        exact fd_tM m hw_zper g (s0 != sq') (fun hb => hsph (bne_iff_ne.mp hb)) u v
      have hsmooth_diag : ContDiff ℝ ↑(⊤ : ℕ∞) (bDg m w) := by
        unfold bDg; refine ContDiff.sum fun i _ => ?_
        have hfx : ContDiff ℝ ↑(⊤ : ℕ∞)
            (fun z : Model 6 => w (z 0) * dBs m z i) := by
          have hc : ∀ j : Fin 6, ContDiff ℝ ↑(⊤ : ℕ∞) (fun z : Model 6 => z j) :=
            fun j => (epr j).contDiff
          refine (hw_smooth.comp (hc 0)).mul ?_
          have hsq : ContDiff ℝ ↑(⊤ : ℕ∞) (fun z : Model 6 => (1 + sq3 (uSp z)) ^ 2) :=
            (contDiff_const.add ((((hc 3).pow 2).add ((hc 4).pow 2)).add ((hc 5).pow 2))).pow 2
          fin_cases i
          · exact contDiff_const
          · exact contDiff_exp.comp (contDiff_const.mul (hc 0))
          · exact contDiff_exp.comp (contDiff_const.mul (hc 0))
          · exact contDiff_const.div hsq fun _ => pow_ne_zero 2 (q3_p _).ne'
          · exact contDiff_const.div hsq fun _ => pow_ne_zero 2 (q3_p _).ne'
          · exact contDiff_const.div hsq fun _ => pow_ne_zero 2 (q3_p _).ne'
        let ci : Model 6 →L[ℝ] Model 6 →L[ℝ] ℝ := (epr i).smulRight (epr i)
        refine (IsBoundedLinearMap.contDiff (𝕜 := ℝ) (E := ℝ)
          (F := Model 6 →L[ℝ] Model 6 →L[ℝ] ℝ) (f := fun r => r • ci)
          { map_add := fun a b => add_smul a b ci
            map_smul := fun a b => mul_smul a b ci
            bound := ⟨‖ci‖ + 1, by positivity, fun r => by
              refine opNorm_le_bound _ (by positivity) fun u =>
                opNorm_le_bound _ (by positivity) fun v => ?_
              change ‖r * ci u v‖ ≤ (‖ci‖ + 1) * ‖r‖ * ‖u‖ * ‖v‖
              calc ‖r * ci u v‖ = ‖r‖ * ‖ci u v‖ := norm_mul r _
                _ ≤ ‖r‖ * (‖ci u‖ * ‖v‖) :=
                    mul_le_mul_of_nonneg_left ((ci u).le_opNorm v) (norm_nonneg r)
                _ ≤ ‖r‖ * (‖ci‖ * ‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right (ci.le_opNorm u) (norm_nonneg v)) (norm_nonneg r)
                _ ≤ (‖ci‖ + 1) * ‖r‖ * ‖u‖ * ‖v‖ := by
                    have : 0 ≤ ‖r‖ * ‖u‖ * ‖v‖ := by positivity
                    nlinarith⟩ }).comp hfx
      have hmd : ContMDiffAt I6 (modelWithCornersSelf ℝ (Model 6 →L[ℝ] Model 6 →L[ℝ] ℝ))
          ↑(⊤ : ℕ∞) (fun q => bDg m w (chartAt (Model 6) p0 q)) p0 :=
        hsmooth_diag.contDiffAt.contMDiffAt.comp p0 (contMDiffAt_extChartAt (I := I6) (x := p0))
      exact hmd.congr_of_eventuallyEq heq }
private lemma cm_mk (m : ℕ) (w : ℝ → ℝ) (hw_smooth : ContDiff ℝ ↑(⊤ : ℕ∞) w)
    (hw_per : ∀ θ, w (θ + 1) = w θ)
    (hw_pos : ∀ θ, 0 < w θ) (p : Mf m) {y : Model 6}
    (hy : y ∈ (chartAt (Model 6) p).target) :
    chartMetric (mkD m w hw_smooth hw_per hw_pos) p y =
      Matrix.diagonal (fun i : Fin 6 => w (y 0) * dBs m y i) := by
  have hw_zper : ∀ (θ : ℝ) (k : ℤ), w (θ + (k : ℝ)) = w θ := fun θ k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      push_cast; have harg : θ + ((n : ℝ) + 1) = (θ + (n : ℝ)) + 1 := by ring
      rw [harg, hw_per]; simpa using ih
    | pred n ih =>
      push_cast; have harg : θ + (-(n : ℝ) - 1) + 1 = θ + (-(n : ℝ)) := by ring
      rw [← hw_per (θ + (-(n : ℝ) - 1)), harg]; simpa using ih
  let ep := chartAt (Model 6) p; let q := ep.symm y; let eq := chartAt (Model 6) q
  have hmem : y ∈ (ep.symm.trans eq).source := ⟨hy, mem_chart_source (Model 6) q⟩
  rcases chart_mem_atlas (Model 6) p with ⟨bp, sp, hbp⟩
  rcases chart_mem_atlas (Model 6) q with ⟨bq, sq', hbq⟩
  have hmem' : y ∈ ((mCh m bp sp).symm.trans (mCh m bq sq')).source := by
    simpa only [← hbp, ← hbq] using hmem
  rcases ex_tM m bp bq sp sq' hmem' with ⟨g, hsph, hev⟩
  have hD : ∀ u0 : Model 6, (mfderiv I6 I6
        ep.symm y u0 : Model 6) = fderiv ℝ (trM m g (sp != sq')) y u0 := by
    intro u0
    have hmd : MDifferentiableAt I6 I6 ep.symm y := ((contMDiffOn_chart_symm (I := I6)
        (n := ↑(⊤ : ℕ∞)) (x := p)).contMDiffAt
        (ep.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
    have hmf : (mfderiv I6 I6
        ep.symm y u0 : Model 6) = fderiv ℝ (ep.symm.trans eq) y u0 := by
      simp only [mfderiv, hmd, ↓reduceIte, writtenInExtChartAt, extChartAt,
        OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, Function.id_comp,
        Set.range_id, fderivWithin_univ]
      rfl
    rw [hmf]
    have hev' : (ep.symm.trans eq : Model 6 → Model 6) =ᶠ[nhds y] trM m g (sp != sq') := by
      filter_upwards [hev] with z' hz'; simpa only [ep, eq, hbp, hbq] using hz'
    rw [hev'.fderiv_eq]
  have hzq : eq q = trM m g (sp != sq') y := by
    have hself := hev.self_of_nhds
    simpa only [← hbp, ← hbq, ep, eq, q, OpenPartialHomeomorph.trans_apply] using hself
  ext i j
  let ei : Model 6 := esg i 1; let ej : Model 6 := esg j 1
  let Di : Model 6 := mfderiv I6 I6 ep.symm y ei; let Dj : Model 6 := mfderiv I6 I6 ep.symm y ej
  have hcm : chartMetric (mkD m w hw_smooth hw_per hw_pos) p y i j =
      bDg m w (eq q) Di Dj := by
    simp only [chartMetric, mkD]; rfl
  rw [hcm]; have hDi : Di = fderiv ℝ (trM m g (sp != sq')) y ei := hD ei
  have hDj : Dj = fderiv ℝ (trM m g (sp != sq')) y ej := hD ej
  rw [hDi, hDj, hzq, diagBilin_apply,
    fd_tM m hw_zper g (sp != sq') (fun hb => hsph (bne_iff_ne.mp hb))]
  have hsingle : ∀ a b : Fin 6, (esg a (1 : ℝ) : Model 6) b =
      if b = a then 1 else 0 := fun a b => by
    rw [PiLp.single_apply]
  have hei : ∀ b : Fin 6, ei b = if b = i then 1 else 0 := hsingle i
  have hej : ∀ b : Fin 6, ej b = if b = j then 1 else 0 := hsingle j
  by_cases hij : i = j
  · subst hij; rw [Matrix.diagonal_apply_eq, sum_eq_single i]
    · simp [hei, hej]
    · intro k _ hki; simp [hei, hki]
    · intro hi; exact absurd (mem_univ i) hi
  · rw [Matrix.diagonal_apply_ne _ hij]; refine sum_eq_zero fun k _ => ?_
    by_cases hki : k = i
    · subst hki; simp [hei, hej, hij]
    · simp [hei, hki]
private noncomputable def gBs (m : ℕ) : SmoothMetric 6 (Mf m) :=
  mkD m (fun _ => 1) contDiff_const (fun _ => rfl) (fun _ => zero_lt_one)
private noncomputable def wFm (m : ℕ) (t : Time) (θ : ℝ) : ℝ := uDl m (θ + 1 / 2 + bet m * t.1)
private lemma wFm_sm (m : ℕ) (t : Time) : ContDiff ℝ ↑(⊤ : ℕ∞) (wFm m t) :=
  (uDel_smooth m).comp ((contDiff_id.add contDiff_const).add contDiff_const)
private lemma wFm_pr (m : ℕ) (t : Time) (θ : ℝ) :
    wFm m t (θ + 1) = wFm m t θ := by
  unfold wFm; rw [show (θ + 1) + 1 / 2 + bet m * t.1 = (θ + 1 / 2 + bet m * t.1) + 1 by ring]
  exact uDel_periodic m _
private lemma wFm_ps (m : ℕ) (t : Time) (θ : ℝ) : 0 < wFm m t θ := uPos m _
private noncomputable def gFm (m : ℕ) (t : Time) : SmoothMetric 6 (Mf m) :=
  mkD m (wFm m t) (wFm_sm m t) (wFm_pr m t) (wFm_ps m t)
private lemma cm_gF (m : ℕ) (t : Time) (p : Mf m) {y : Model 6}
    (hy : y ∈ (chartAt (Model 6) p).target) :
    chartMetric (gFm m t) p y = Matrix.diagonal (fun i : Fin 6 => wFm m t (y 0) * dBs m y i) :=
  cm_mk m (wFm m t) (wFm_sm m t) (wFm_pr m t) (wFm_ps m t) p hy
private noncomputable def liftPeriodic (m : ℕ) (f : ℝ → ℝ) (hf_per : ∀ θ, f (θ + 1) = f θ) :
    Mf m → ℝ :=
  fun p =>
    Quotient.liftOn p.1 (fun x : ℝ × ℝ × ℝ => f x.1) fun x y hxy => by
      rcases hxy with ⟨g, rfl⟩; simp only [solAct]
      induction g.1 using Int.induction_on with
      | zero => simp
      | succ n ih =>
        push_cast
        rw [show x.1 + ((n : ℝ) + 1) = (x.1 + (n : ℝ)) + 1 by ring, hf_per]; simpa using ih
      | pred n ih =>
        push_cast
        rw [← hf_per (x.1 + (-(n : ℝ) - 1)),
          show x.1 + (-(n : ℝ) - 1) + 1 = x.1 + (-(n : ℝ)) by ring]; simpa using ih
private lemma liftPeriodic_chart (m : ℕ) (f : ℝ → ℝ) (hf_per : ∀ θ, f (θ + 1) = f θ)
    (p : Mf m) {q : Mf m} (hq : q ∈ (chartAt (Model 6) p).source) :
    liftPeriodic m f hf_per q = f (chartAt (Model 6) p q 0) := by
  have h := (chartAt (Model 6) p).left_inv hq; rcases chart_mem_atlas (Model 6) p with ⟨b, s, hbs⟩
  have h1 : sMk m (uSl (chartAt (Model 6) p q)) = q.1 := by
    have := congrArg Prod.fst h
    simpa only [hbs, mCs] using this
  unfold liftPeriodic; rw [← h1]
  rfl
private lemma liftPeriodic_smooth (m : ℕ) (f : ℝ → ℝ) (hf_per : ∀ θ, f (θ + 1) = f θ)
    (hf_smooth : ContDiff ℝ ↑(⊤ : ℕ∞) f) :
    ContMDiff I6 I1
      ↑(⊤ : ℕ∞) (liftPeriodic m f hf_per) := by
  intro p; have hsrc : (chartAt (Model 6) p).source ∈ nhds p := chart_source_mem_nhds (Model 6) p
  have heq : ∀ᶠ q in nhds p, liftPeriodic m f hf_per q = f (chartAt (Model 6) p q 0) := by
    filter_upwards [hsrc] with q hq using liftPeriodic_chart m f hf_per p hq
  have hfn : ContDiff ℝ ↑(⊤ : ℕ∞) (fun z : Model 6 => f (z 0)) := hf_smooth.comp (epr 0).contDiff
  exact (hfn.contDiffAt.contMDiffAt.comp p
    (contMDiffAt_extChartAt (I := I6) (x := p))).congr_of_eventuallyEq
    heq
private lemma cf_gF (m : ℕ) (s t : Time) : ∃ u : Mf m → ℝ, ContMDiff I6 I1 ↑(⊤ : ℕ∞) u ∧
      ∀ p, 0 < u p ∧ ∀ v w, (gFm m t).inner p v w = u p * (gFm m s).inner p v w := by
  let f : ℝ → ℝ := fun θ => wFm m t θ / wFm m s θ
  have hf_per : ∀ θ, f (θ + 1) = f θ := fun θ => by
    simp only [f, wFm_pr]
  have hf_smooth : ContDiff ℝ ↑(⊤ : ℕ∞) f :=
    (wFm_sm m t).div (wFm_sm m s) (fun θ => (wFm_ps m s θ).ne')
  refine ⟨liftPeriodic m f hf_per, liftPeriodic_smooth m f hf_per hf_smooth, fun p => ?_⟩
  rw [liftPeriodic_chart m f hf_per p (mem_chart_source (Model 6) p)]
  refine ⟨div_pos (wFm_ps m t _) (wFm_ps m s _), fun v w => ?_⟩
  let vm : Model 6 := v; let wm : Model 6 := w
  have hinner : ∀ r : Time, (gFm m r).inner p v w =
      bDg m (wFm m r) (chartAt (Model 6) p p) vm wm := fun _ => by
    simp only [gFm, mkD]; rfl
  rw [hinner t, hinner s]; rw [diagBilin_apply, diagBilin_apply, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hne : wFm m s (chartAt (Model 6) p p 0) ≠ 0 := (wFm_ps m s _).ne'; simp only [f]
  field_simp
private lemma smoothTopologyPath_famMetric (m : ℕ) : smoothTopologyPath (gFm m) := by
  intro p i j k
  let F : ℝ × Model 6 → ℝ := fun z =>
    if i = j then uDl m (z.2 0 + 1 / 2 + bet m * z.1) * dBs m z.2 i else 0
  have hF_smooth : ContDiff ℝ ↑(⊤ : ℕ∞) F := by
    by_cases hij : i = j
    · have hFeq : F = fun z => uDl m (z.2 0 + 1 / 2 + bet m * z.1) * dBs m z.2 i := by
        ext z; simp [F, hij]
      rw [hFeq]
      have hc : ∀ l : Fin 6, ContDiff ℝ ↑(⊤ : ℕ∞) (fun z : ℝ × Model 6 => z.2 l) :=
        fun l => ((epr l).contDiff).comp contDiff_snd
      have hw : ContDiff ℝ ↑(⊤ : ℕ∞) (fun z : ℝ × Model 6 => uDl m (z.2 0 + 1 / 2 + bet m * z.1)) :=
        (uDel_smooth m).comp (((hc 0).add contDiff_const).add (contDiff_const.mul contDiff_fst))
      have hsq : ContDiff ℝ ↑(⊤ : ℕ∞) (fun z : ℝ × Model 6 => (1 + sq3 (uSp z.2)) ^ 2) :=
        (contDiff_const.add ((((hc 3).pow 2).add ((hc 4).pow 2)).add ((hc 5).pow 2))).pow 2
      refine hw.mul ?_
      fin_cases i
      · exact contDiff_const
      · exact contDiff_exp.comp (contDiff_const.mul (hc 0))
      · exact contDiff_exp.comp (contDiff_const.mul (hc 0))
      · exact contDiff_const.div hsq fun _ => pow_ne_zero 2 (q3_p _).ne'
      · exact contDiff_const.div hsq fun _ => pow_ne_zero 2 (q3_p _).ne'
      · exact contDiff_const.div hsq fun _ => pow_ne_zero 2 (q3_p _).ne'
    · simp only [F, hij, ↓reduceIte]; exact contDiff_const
  have hpart_cont : Continuous
      (fun z : Time × Model 6 => iteratedFDeriv ℝ k (fun x => F (z.1.1, x)) z.2) := by
    have hfull : Continuous (iteratedFDeriv ℝ k F) :=
      hF_smooth.continuous_iteratedFDeriv (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
    let inr : Model 6 →L[ℝ] ℝ × Model 6 := ContinuousLinearMap.inr ℝ ℝ (Model 6)
    have heq : (fun z : Time × Model 6 => iteratedFDeriv ℝ k (fun x => F (z.1.1, x)) z.2) =
        fun z => (iteratedFDeriv ℝ k F (z.1.1, z.2)).compContinuousLinearMap fun _ => inr := by
      ext z v
      have haff : (fun x : Model 6 => F (z.1.1, x)) = fun x => F ((z.1.1, (0 : Model 6)) + inr x) :=
        by ext x; simp [inr]
      have hsh_smooth : ContDiff ℝ ↑(⊤ : ℕ∞)
          (fun y : ℝ × Model 6 => F ((z.1.1, (0 : Model 6)) + y)) :=
        hF_smooth.comp (contDiff_const.add contDiff_id)
      rw [haff]
      change iteratedFDeriv ℝ k ((fun y => F ((z.1.1, (0 : Model 6)) + y)) ∘ inr) z.2 v = _
      have hcomp := inr.iteratedFDeriv_comp_right (f := fun y => F ((z.1.1, (0 : Model 6)) + y))
        (x := z.2) (i := k) hsh_smooth (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
      have htr : iteratedFDeriv ℝ k (fun y => F ((z.1.1, (0 : Model 6)) + y)) (inr z.2) =
          iteratedFDeriv ℝ k F ((z.1.1, (0 : Model 6)) + inr z.2) :=
        congrFun (iteratedFDeriv_comp_add_left' (f := F) k (z.1.1, (0 : Model 6))) (inr z.2)
      have hz : (z.1.1, (0 : Model 6)) + inr z.2 = (z.1.1, z.2) := by simp [inr]
      rw [hcomp, htr, hz]
    rw [heq]
    let pull : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × Model 6) ℝ →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin k => Model 6) ℝ :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => inr)
    exact pull.continuous.comp (hfull.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  refine hpart_cont.continuousOn.congr fun z hz => ?_
  have hopen : IsOpen (chartAt (Model 6) p).target := (chartAt (Model 6) p).open_target
  have heqOn : Set.EqOn (fun x => chartMetric (gFm m z.1) p x i j)
      (fun x => F (z.1.1, x)) (chartAt (Model 6) p).target := by
    intro x hx
    dsimp only
    rw [cm_gF m z.1 p hx]
    by_cases hij : i = j
    · subst hij; simp [F, wFm]
    · rw [Matrix.diagonal_apply_ne _ hij]; simp [F, hij]
  have h1 : iteratedFDerivWithin ℝ k (fun x => chartMetric (gFm m z.1) p x i j)
      (chartAt (Model 6) p).target z.2 =
      iteratedFDeriv ℝ k (fun x => chartMetric (gFm m z.1) p x i j) z.2 :=
    iteratedFDerivWithin_of_isOpen k hopen hz.2
  have h2 : iteratedFDerivWithin ℝ k (fun x => F (z.1.1, x)) (chartAt (Model 6) p).target z.2 =
      iteratedFDeriv ℝ k (fun x => F (z.1.1, x)) z.2 :=
    iteratedFDerivWithin_of_isOpen k hopen hz.2
  exact h1.symm.trans ((iteratedFDerivWithin_congr heqOn hz.2 k).trans h2)

/-! ### Part 3B: Exact Christoffel symbols, diagonal Ricci eigenvalues, and constant scalar curv -/

private lemma cderiv_congr {n : ℕ} (i : Fin n) {f g : Model n → ℝ} {x : Model n}
    (h : EventuallyEq (nhds x) f g) :
    cderiv i f x = cderiv i g x := by
  unfold cderiv coordinateDerivative; rw [h.fderiv_eq]
private lemma christoffel_congr {n : ℕ} {g h : ChartMetric n} {x : Model n}
    (heq : EventuallyEq (nhds x) g h) (a i j : Fin n) :
    christoffel g x a i j = christoffel h x a i j := by
  have hx : g x = h x := heq.self_of_nhds
  have hd : ∀ (k r s : Fin n), cderiv k (fun y => g y r s) x =
        cderiv k (fun y => h y r s) x := fun k r s =>
    cderiv_congr k (heq.fun_comp fun M => M r s)
  unfold christoffel; rw [hx]; congr 1
  refine sum_congr rfl fun b _ => ?_
  dsimp only [cderiv] at hd; rw [hd i j b, hd j i b, hd b i j]
private lemma ricci_congr {n : ℕ} {g h : ChartMetric n} {x : Model n}
    (heq : EventuallyEq (nhds x) g h) (j k : Fin n) :
    ricci g x j k = ricci h x j k := by
  have hch : ∀ (a p q : Fin n), EventuallyEq (nhds x) (fun y => christoffel g y a p q)
        (fun y => christoffel h y a p q) := fun a p q =>
    heq.eventually_nhds.mono fun _ hy => christoffel_congr hy a p q
  have hch0 : ∀ (a p q : Fin n), christoffel g x a p q = christoffel h x a p q :=
    fun a p q => christoffel_congr heq a p q
  unfold ricci; refine sum_congr rfl fun a _ => ?_
  unfold curvature; have hd1 := cderiv_congr a (hch a j k); have hd2 := cderiv_congr j (hch a a k)
  dsimp only [cderiv] at hd1 hd2; rw [hd1, hd2]; congr 1
  refine sum_congr rfl fun b _ => ?_
  rw [hch0 a a b, hch0 b j k, hch0 a j b, hch0 b a k]
private lemma scalar_congr {n : ℕ} {g h : ChartMetric n} {x : Model n}
    (heq : EventuallyEq (nhds x) g h) :
    scalar g x = scalar h x := by
  have hx : g x = h x := heq.self_of_nhds; unfold scalar
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hx, ricci_congr heq i j]
private lemma cd_fd {n : ℕ} (i : Fin n) {f : Model n → ℝ}
    {L : Model n →L[ℝ] ℝ} {x : Model n} (hf : HasFDerivAt f L x) :
    cderiv i f x = L (esg i 1) := by
  unfold cderiv coordinateDerivative; rw [hf.fderiv]
private lemma es6 (a b : Fin 6) :
    (esg a (1 : ℝ) : Model 6) b = if b = a then 1 else 0 := by
  rw [PiLp.single_apply]
private lemma coordDeriv_coord6 (i j : Fin 6) (x : Model 6) :
    cderiv i (fun y : Model 6 => y j) x = if j = i then 1 else 0 := by
  have hd : HasFDerivAt (fun y : Model 6 => y j) (epr j) x := (epr j).hasFDerivAt; rw [cd_fd i hd]
  exact es6 i j
private lemma hasFDerivAt_comp_zero {f : ℝ → ℝ} {f' : ℝ} (x : Model 6)
    (hf : HasDerivAt f f' (x 0)) :
    HasFDerivAt (fun y : Model 6 => f (y 0))
      (smulRight (epr 0) f') x := by
  have hc : HasFDerivAt (fun y : Model 6 => f (y 0)) (f' • (epr 0)) x :=
    hf.comp_hasFDerivAt x (epr 0).hasFDerivAt
  have hL : f' • (epr (0 : Fin 6)) =
      smulRight (epr 0) f' := by
    ext v; simp [mul_comm]
  exact hL ▸ hc
private lemma coordDeriv_comp_zero (i : Fin 6) {f : ℝ → ℝ} {f' : ℝ} (x : Model 6)
    (hf : HasDerivAt f f' (x 0)) :
    cderiv i (fun y : Model 6 => f (y 0)) x = if i = 0 then f' else 0 := by
  rw [cd_fd i (hasFDerivAt_comp_zero x hf)]; change ((esg i (1 : ℝ) : Model 6) 0) * f' = _; rw [es6]
  by_cases hi : i = 0
  · subst hi; simp
  · have h0i : (0 : Fin 6) ≠ i := fun h => hi h.symm
    simp [hi, h0i]
private lemma isSphIdx_iff (i : Fin 6) : (3 ≤ i.1) ↔ (i = 3 ∨ i = 4 ∨ i = 5) := by
  fin_cases i <;> simp
private noncomputable def sphFactor (m : ℕ) (x : Model 6) : ℝ := 4 * radSq m / (1 + sq3 (uSp x)) ^ 2
private noncomputable def sphEta (x : Model 6) (i : Fin 6) : ℝ :=
  if 3 ≤ i.1 then -2 * x i / (1 + sq3 (uSp x)) else 0
private lemma hasFDerivAt_sq3 (x : Model 6) : HasFDerivAt (fun y : Model 6 => sq3 (uSp y))
      ((2 * x 3) • (epr 3) + (2 * x 4) • (epr 4) +
        (2 * x 5) • (epr 5)) x := by
  have hsqi : ∀ j : Fin 6, HasFDerivAt (fun y : Model 6 => y j ^ 2)
      ((2 * x j) • (epr j)) x := fun j => by
    have hp := (epr j).hasFDerivAt (x := x)
    have hm : HasFDerivAt (fun y : Model 6 => y j * y j) (x j • (epr j) +
          x j • (epr j)) x := hp.mul hp
    have hL : x j • (epr j) + x j • (epr j) =
        (2 * x j) • (epr j) := by
      ext v; change x j * v j + x j * v j = 2 * x j * v j; ring
    simpa only [sq] using (hL ▸ hm)
  exact ((hsqi 3).add (hsqi 4)).add (hsqi 5)
private lemma coordDeriv_sq3 (i : Fin 6) (x : Model 6) :
    cderiv i (fun y : Model 6 => sq3 (uSp y)) x =
      if 3 ≤ i.1 then 2 * x i else 0 := by
  rw [cd_fd i (hasFDerivAt_sq3 x)]
  have hs : ∀ a b : Fin 6, (epr a) (esg b 1) = if a = b then 1 else 0 := fun a b => es6 b a
  fin_cases i <;> simp [hs]
private lemma hasFDerivAt_one_add_sq3 (x : Model 6) :
    HasFDerivAt (fun y : Model 6 => 1 + sq3 (uSp y)) ((2 * x 3) • (epr 3) + (2 * x 4) • (epr 4) +
        (2 * x 5) • (epr 5)) x := by
  have h := (hasFDerivAt_sq3 x).const_add (1 : ℝ); exact h
private lemma coordDeriv_sphFactor (m : ℕ) (i : Fin 6) (x : Model 6) :
    cderiv i (sphFactor m) x = 2 * sphEta x i * sphFactor m x := by
  set S : ℝ := 1 + sq3 (uSp x); have h1p : S ≠ 0 := (q3_p _).ne'
  let dS : Model 6 →L[ℝ] ℝ := (2 * x 3) • (epr 3) + (2 * x 4) • (epr 4) + (2 * x 5) • (epr 5)
  have hd1 : HasFDerivAt (fun y : Model 6 => 1 + sq3 (uSp y)) dS x := hasFDerivAt_one_add_sq3 x
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * S) S := by
    have hm : HasDerivAt (fun s : ℝ => s * s) (1 * S + S * 1) S :=
      (hasDerivAt_id S).mul (hasDerivAt_id S)
    have hv : 1 * S + S * 1 = 2 * S := by ring
    simpa only [sq] using (hv ▸ hm)
  have hg : HasDerivAt (fun s : ℝ => (s ^ 2)⁻¹) (-2 * (S ^ 3)⁻¹) S := by
    have hi : HasDerivAt (fun s : ℝ => (s ^ 2)⁻¹) (-(2 * S) / (S ^ 2) ^ 2) S :=
      hsq.inv (pow_ne_zero 2 h1p)
    have hv : -(2 * S) / (S ^ 2) ^ 2 = -2 * (S ^ 3)⁻¹ := by field_simp
    exact hv ▸ hi
  have hgc : HasFDerivAt (fun y : Model 6 => ((1 + sq3 (uSp y)) ^ 2)⁻¹)
      (smulRight dS (-2 * (S ^ 3)⁻¹)) x := by
    have hL : (-2 * (S ^ 3)⁻¹) • dS = smulRight dS (-2 * (S ^ 3)⁻¹) := by ext v; simp [mul_comm]
    simpa only [Function.comp_def, hL] using hg.comp_hasFDerivAt x hd1
  have hd2 := hgc.const_mul (4 * radSq m)
  have hfn : sphFactor m = fun y => 4 * radSq m * ((1 + sq3 (uSp y)) ^ 2)⁻¹ := by
    ext y; unfold sphFactor; rw [div_eq_mul_inv]
  rw [hfn, cd_fd i hd2]
  have hs : ∀ a b : Fin 6, (epr a) (esg b 1) = if a = b then 1 else 0 := fun a b => es6 b a
  have hval : dS (esg i 1) = if 3 ≤ i.1 then 2 * x i else 0 := by fin_cases i <;> simp [dS, hs]
  change 4 * radSq m * (dS (esg i 1) * (-2 * (S ^ 3)⁻¹)) =
    2 * sphEta x i * (4 * radSq m * (S ^ 2)⁻¹)
  rw [hval]; unfold sphEta; have hSdef : 1 + sq3 (uSp x) = S := rfl; rw [hSdef]
  by_cases hi3 : 3 ≤ i.1
  · simp only [hi3, ↓reduceIte]; field_simp
  · simp only [hi3, ↓reduceIte]; ring
private lemma coordDeriv_sphEta (i k : Fin 6) (x : Model 6) (hk : 3 ≤ k.1) :
    cderiv i (fun y => sphEta y k) x = if 3 ≤ i.1 then
        ((if k = i then -2 * (1 + sq3 (uSp x)) else 0) + 4 * x k * x i) / (1 + sq3 (uSp x)) ^ 2
      else 0 := by
  set S : ℝ := 1 + sq3 (uSp x); have h1p : S ≠ 0 := (q3_p _).ne'
  have hfn : (fun y : Model 6 => sphEta y k) =
      fun y => (-2 * y k) * (1 + sq3 (uSp y))⁻¹ := by
    ext y; simp [sphEta, hk, div_eq_mul_inv]
  let dS : Model 6 →L[ℝ] ℝ := (2 * x 3) • (epr 3) + (2 * x 4) • (epr 4) + (2 * x 5) • (epr 5)
  have hd1 : HasFDerivAt (fun y : Model 6 => 1 + sq3 (uSp y)) dS x := hasFDerivAt_one_add_sq3 x
  have hinv : HasFDerivAt (fun y : Model 6 => (1 + sq3 (uSp y))⁻¹)
      (smulRight dS (-(S ^ 2)⁻¹)) x := by
    have hL : (-(S ^ 2)⁻¹) • dS = smulRight dS (-(S ^ 2)⁻¹) := by ext v; simp [mul_comm]
    simpa only [Function.comp_def, hL] using (hasDerivAt_inv h1p).comp_hasFDerivAt x hd1
  have hnum : HasFDerivAt (fun y : Model 6 => (-2 : ℝ) * y k) ((-2 : ℝ) • (epr k)) x :=
    ((epr k).hasFDerivAt (x := x)).const_mul (-2)
  have hprod : HasFDerivAt (fun y : Model 6 => ((-2 : ℝ) * y k) * (1 + sq3 (uSp y))⁻¹)
      (((-2 : ℝ) * x k) • smulRight dS (-(S ^ 2)⁻¹) + S⁻¹ • ((-2 : ℝ) • (epr k))) x := hnum.mul hinv
  rw [hfn, cd_fd i hprod]
  have hs : ∀ a b : Fin 6, (epr a) (esg b 1) = if a = b then 1 else 0 := fun a b => es6 b a
  have hval : dS (esg i 1) = if 3 ≤ i.1 then 2 * x i else 0 := by fin_cases i <;> simp [dS, hs]
  have hpk : (epr k) (esg i 1) = if k = i then 1 else 0 := hs k i
  change (-2 * x k) * (dS (esg i 1) * (-(S ^ 2)⁻¹)) + S⁻¹ * (-2 * (epr k) (esg i 1)) = _
  rw [hval, hpk]
  by_cases hi3 : 3 ≤ i.1
  · simp only [hi3, ↓reduceIte]
    by_cases hki : k = i
    · simp only [hki, ↓reduceIte]; field_simp; ring
    · simp only [hki, ↓reduceIte]; field_simp; ring
  · have hki : k ≠ i := fun h => hi3 (h ▸ hk); simp only [hi3, hki, ↓reduceIte]; ring
private noncomputable def mDg (m : ℕ) (w : ℝ → ℝ) : ChartMetric 6 :=
  fun y => Matrix.diagonal (fun i : Fin 6 => w (y 0) * dBs m y i)
private lemma coordDeriv_diagEntry (m : ℕ) {w : ℝ → ℝ}
    (hw : ContDiff ℝ ↑(⊤ : ℕ∞) w) (i b : Fin 6) (x : Model 6) :
    let fp := deriv w (x 0) / (2 * w (x 0)); let d := w (x 0) * dBs m x b
    (0 < w (x 0)) →
    cderiv i (fun y => w (y 0) * dBs m y b) x = if i = 0 then
        (if b = 0 then 2 * fp * d else if b = 1 then 2 * (fp - lam m) * d
         else if b = 2 then 2 * (fp + lam m) * d
         else 2 * fp * d)
      else if 3 ≤ i.1 then
        (if 3 ≤ b.1 then 2 * sphEta x i * d else 0)
      else 0 := by
  intro fp d hw0; have hwne : w (x 0) ≠ 0 := hw0.ne'
  have hwd : HasDerivAt w (deriv w (x 0)) (x 0) :=
    (hw.differentiable (by simp) (x 0)).hasDerivAt
  have hprod_deriv : ∀ {f : Model 6 → ℝ} (hf : DifferentiableAt ℝ f x),
      cderiv i (fun y => w (y 0) * f y) x = cderiv i (fun y => w (y 0)) x * f x +
          w (x 0) * cderiv i f x := fun {f} hf => by
    let Lw : Model 6 →L[ℝ] ℝ := smulRight (epr 0) (deriv w (x 0))
    have hwc' : HasFDerivAt (fun y : Model 6 => w (y 0)) Lw x := hasFDerivAt_comp_zero x hwd
    have hp : HasFDerivAt (fun y : Model 6 => w (y 0) * f y)
        (w (x 0) • fderiv ℝ f x + f x • Lw) x := hwc'.mul hf.hasFDerivAt
    rw [cd_fd i hp, cd_fd i hwc', cd_fd i hf.hasFDerivAt]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hdw := coordDeriv_comp_zero i x hwd
  have hexp_d : ∀ c : ℝ, HasDerivAt (fun s : ℝ => exp (c * s))
      (c * exp (c * x 0)) (x 0) := fun c => by
    have hc : HasDerivAt (fun s : ℝ => exp (c * s)) (exp (c * x 0) * (c * 1)) (x 0) :=
      (hasDerivAt_exp (c * x 0)).comp (x 0) ((hasDerivAt_id (x 0)).const_mul c)
    have hv : exp (c * x 0) * (c * 1) = c * exp (c * x 0) := by ring
    exact hv ▸ hc
  have hsph_diff : DifferentiableAt ℝ (sphFactor m) x := by
    have hfn : sphFactor m = fun y => 4 * radSq m * ((1 + sq3 (uSp y)) ^ 2)⁻¹ := by
      ext y; unfold sphFactor; rw [div_eq_mul_inv]
    rw [hfn]
    exact (((hasFDerivAt_one_add_sq3 x).differentiableAt.pow 2).inv
      (pow_ne_zero 2 (q3_p _).ne')).const_mul (4 * radSq m)
  have hfp_def : fp = deriv w (x 0) / (2 * w (x 0)) := rfl
  have hstep : ∀ (hb_eq : (fun y : Model 6 => dBs m y b) = sphFactor m),
      cderiv i (fun y => w (y 0) * dBs m y b) x = if i = 0 then 2 * fp * d
        else if 3 ≤ i.1 then 2 * sphEta x i * d else 0 := by
    intro hb_eq
    have hfn : (fun y : Model 6 => w (y 0) * dBs m y b) =
        fun y => w (y 0) * sphFactor m y := by ext y; rw [congrFun hb_eq y]
    rw [hfn, hprod_deriv hsph_diff, hdw, coordDeriv_sphFactor]
    have hd_eq : d = w (x 0) * sphFactor m x := congrArg (w (x 0) * ·) (congrFun hb_eq x)
    rw [hd_eq]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte, hfp_def, sphEta, Fin.val_zero, show ¬(3 ≤ (0 : ℕ)) by norm_num]
      field_simp; ring
    · simp only [hi0, ↓reduceIte, zero_mul, zero_add]
      by_cases hi3 : 3 ≤ i.1
      · simp only [hi3, ↓reduceIte]; ring
      · simp only [hi3, ↓reduceIte, sphEta, mul_zero, zero_mul]
  fin_cases b
  · change cderiv i (fun y => w (y 0) * 1) x = _
    have hd0 : d = w (x 0) := by change w (x 0) * dBs m x 0 = _; simp [dBs]
    simp only [Fin.zero_eta, mul_one, hdw, Fin.isValue, ↓reduceIte, show ¬(3 ≤ (0 : ℕ)) by norm_num]
    by_cases hi0 : i = 0
    · subst hi0; rw [if_pos rfl, if_pos rfl, hfp_def, hd0]; field_simp
    · simp [hi0]
  · change cderiv i (fun y => w (y 0) * exp (-2 * lam m * y 0)) x = _
    have hd1 : d = w (x 0) * exp (-2 * lam m * x 0) := rfl
    have hdiff : DifferentiableAt ℝ (fun y : Model 6 => exp (-2 * lam m * y 0)) x :=
      (hasFDerivAt_comp_zero x (hexp_d (-2 * lam m))).differentiableAt
    rw [hprod_deriv hdiff, hdw, coordDeriv_comp_zero i x (hexp_d (-2 * lam m))]
    by_cases hi0 : i = 0
    · subst hi0; simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, hfp_def, hd1]
      field_simp; ring
    · simp [hi0]
  · change cderiv i (fun y => w (y 0) * exp (2 * lam m * y 0)) x = _
    have hd2 : d = w (x 0) * exp (2 * lam m * x 0) := rfl
    have hdiff : DifferentiableAt ℝ (fun y : Model 6 => exp (2 * lam m * y 0)) x :=
      (hasFDerivAt_comp_zero x (hexp_d (2 * lam m))).differentiableAt
    rw [hprod_deriv hdiff, hdw, coordDeriv_comp_zero i x (hexp_d (2 * lam m))]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [show (⟨2, by omega⟩ : Fin 6) = 2 from rfl, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        hfp_def, hd2]
      field_simp
    · simp [hi0]
  · exact hstep rfl
  · exact hstep rfl
  · exact hstep rfl
private noncomputable def chC (m : ℕ) (w : ℝ → ℝ) (x : Model 6) (a i j : Fin 6) : ℝ :=
  let fp := deriv w (x 0) / (2 * w (x 0))
  if a = 0 then
    if i = j then
      (if i = 0 then fp else if i = 1 then -(fp - lam m) * exp (-2 * lam m * x 0)
       else if i = 2 then -(fp + lam m) * exp (2 * lam m * x 0)
       else -fp * sphFactor m x)
    else 0
  else if a = 1 then
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then fp - lam m else 0
  else if a = 2 then
    if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then fp + lam m else 0
  else
    (if (i = 0 ∧ j = a) ∨ (i = a ∧ j = 0) then fp else 0) + (if 3 ≤ i.1 ∧ 3 ≤ j.1 then
        (if j = a then sphEta x i else 0) + (if i = a then sphEta x j else 0) -
          (if i = j then sphEta x a else 0)
       else 0)
private lemma ch_mD (m : ℕ) {w : ℝ → ℝ}
    (hw : ContDiff ℝ ↑(⊤ : ℕ∞) w) (hw_pos : ∀ θ, 0 < w θ)
    (x : Model 6) (a i j : Fin 6) :
    christoffel (mDg m w) x a i j = chC m w x a i j := by
  unfold christoffel
  have hinv : (mDg m w x)⁻¹ =
      Matrix.diagonal (fun b : Fin 6 => (w (x 0) * dBs m x b)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    change Matrix.diagonal (fun b : Fin 6 => w (x 0) * dBs m x b) * _ = 1
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext b
    exact mul_inv_cancel₀ (mul_ne_zero (hw_pos (x 0)).ne' (dBp m x b).ne')
  rw [hinv, sum_eq_single a]; rotate_left
  · intro b _ hba; rw [Matrix.diagonal_apply_ne _ hba.symm, zero_mul]
  · intro ha; exact absurd (mem_univ a) ha
  rw [Matrix.diagonal_apply_eq]
  have hdiag_d : ∀ (k r s : Fin 6), cderiv k (fun y => mDg m w y r s) x =
        if r = s then cderiv k (fun y => w (y 0) * dBs m y r) x else 0 := by
    intro k r s
    by_cases hrs : r = s
    · subst hrs; simp [mDg]
    · simp only [hrs, ↓reduceIte, mDg, Matrix.diagonal_apply_ne _ hrs]
      unfold cderiv coordinateDerivative; simp
  dsimp only [cderiv] at hdiag_d; rw [hdiag_d i j a, hdiag_d j i a, hdiag_d a i j]
  have hwne : w (x 0) ≠ 0 := (hw_pos (x 0)).ne'
  have hbne : dBs m x a ≠ 0 := (dBp m x a).ne'
  have hb_sph : ∀ r : Fin 6, 3 ≤ r.1 → dBs m x r = sphFactor m x := fun r hr => by
    rcases (isSphIdx_iff r).mp hr with rfl | rfl | rfl <;> rfl
  have idx_cases : ∀ r : Fin 6, r = 0 ∨ r = 1 ∨ r = 2 ∨ 3 ≤ r.1 := fun r => by
    fin_cases r <;> simp
  have hnot3 : ∀ r : Fin 6, (r = 0 ∨ r = 1 ∨ r = 2) → ¬(3 ≤ r.1) := by
    rintro r (rfl | rfl | rfl) <;> norm_num
  have hne012 : ∀ r : Fin 6, 3 ≤ r.1 → r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 2 := by
    intro r hr; rcases (isSphIdx_iff r).mp hr with rfl | rfl | rfl <;> simp
  set fp : ℝ := deriv w (x 0) / (2 * w (x 0))
  have hd_simp : ∀ (k r : Fin 6), cderiv k (fun y => w (y 0) * dBs m y r) x = if k = 0 then
          2 * (if r = 1 then fp - lam m else if r = 2 then fp + lam m else fp) *
            (w (x 0) * dBs m x r)
        else if 3 ≤ k.1 ∧ 3 ≤ r.1 then 2 * sphEta x k * (w (x 0) * dBs m x r)
        else 0 := fun k r => by
    rw [coordDeriv_diagEntry m hw k r x (hw_pos (x 0))]
    simp only [show deriv w (x 0) / (2 * w (x 0)) = fp from rfl]
    by_cases hk0 : k = 0
    · rw [if_pos hk0, if_pos hk0]
      by_cases hr0 : r = 0
      · subst hr0; simp
      · by_cases hr1 : r = 1
        · subst hr1; simp
        · by_cases hr2 : r = 2
          · subst hr2; simp
          · simp [hr0, hr1, hr2]
    · rw [if_neg hk0, if_neg hk0]
      by_cases hk3 : 3 ≤ k.1 <;> by_cases hr3 : 3 ≤ r.1 <;> simp [hk3, hr3]
  have hval : ∀ (c : Prop) [Decidable c] (k r : Fin 6),
      (if c then cderiv k (fun y => w (y 0) * dBs m y r) x else 0) = if c then
          (if k = 0 then
            2 * (if r = 1 then fp - lam m else if r = 2 then fp + lam m else fp) *
              (w (x 0) * dBs m x r)
           else if 3 ≤ k.1 ∧ 3 ≤ r.1 then 2 * sphEta x k * (w (x 0) * dBs m x r)
           else 0)
        else 0 := fun c _ k r => by rw [hd_simp k r]
  rw [hval (j = a) i j, hval (i = a) j i, hval (i = j) a i]
  simp only [chC, show deriv w (x 0) / (2 * w (x 0)) = fp from rfl]
  rcases idx_cases a with rfl | rfl | rfl | ha3
  · simp only [↓reduceIte]
    by_cases hij : i = j
    · subst hij; have hba : dBs m x 0 = 1 := rfl
      rcases idx_cases i with rfl | rfl | rfl | hi3
      · simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, hba]; field_simp; ring
      · simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, hba,
          show dBs m x 1 = exp (-2 * lam m * x 0) from rfl]; field_simp; ring
      · simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, hba,
          show dBs m x 2 = exp (2 * lam m * x 0) from rfl]; field_simp; ring
      · rcases hne012 i hi3 with ⟨h0, h1, h2⟩
        simp only [h0, h1, h2, ↓reduceIte, hba, hb_sph i hi3]; field_simp; ring
    · by_cases hi0 : i = 0
      · subst hi0; have hj0 : j ≠ 0 := Ne.symm hij
        simp [hj0, Ne.symm hj0]
      · by_cases hj0 : j = 0
        · subst hj0; simp [hi0]
        · simp [hij, hi0, hj0]
  · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, hnot3 1 (Or.inr (Or.inl rfl)), false_and]
    by_cases h1 : i = 0 ∧ j = 1
    · rcases h1 with ⟨rfl, rfl⟩; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
        true_or]; field_simp; ring
    · by_cases h2 : i = 1 ∧ j = 0
      · rcases h2 with ⟨rfl, rfl⟩; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
          or_true]; field_simp; ring
      · have hj1 : j = 1 → i ≠ 0 := fun hj hi => h1 ⟨hi, hj⟩
        have hi1 : i = 1 → j ≠ 0 := fun hi hj => h2 ⟨hi, hj⟩
        by_cases hja : j = 1 <;> by_cases hia : i = 1 <;> simp [hja, hia, hj1, hi1]
  · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, hnot3 2 (Or.inr (Or.inr rfl)), false_and]
    by_cases h1 : i = 0 ∧ j = 2
    · rcases h1 with ⟨rfl, rfl⟩; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
        true_or]; field_simp; ring
    · by_cases h2 : i = 2 ∧ j = 0
      · rcases h2 with ⟨rfl, rfl⟩; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
          or_true]; field_simp; ring
      · have hj2 : j = 2 → i ≠ 0 := fun hj hi => h1 ⟨hi, hj⟩
        have hi2 : i = 2 → j ≠ 0 := fun hi hj => h2 ⟨hi, hj⟩
        by_cases hja : j = 2 <;> by_cases hia : i = 2 <;> simp [hja, hia, hj2, hi2]
  · rcases hne012 a ha3 with ⟨ha0, ha1, ha2⟩; have hspha : dBs m x a = sphFactor m x := hb_sph a ha3
    have hsne : sphFactor m x ≠ 0 := hspha ▸ hbne
    simp only [ha0, ha1, ha2, ha3, ↓reduceIte, true_and]
    by_cases hi0 : i = 0
    · subst hi0; have hi3 : ¬(3 ≤ (0 : Fin 6).1) := by norm_num
      by_cases hja : j = a
      · subst hja
        simp only [ha0, ha1, ha2, hi3, Ne.symm ha0, ↓reduceIte, and_self, true_or, false_and, hspha]
        field_simp; ring
      · simp [hja, Ne.symm ha0]
    · by_cases hj0 : j = 0
      · subst hj0; have hj3 : ¬(3 ≤ (0 : Fin 6).1) := by norm_num
        by_cases hia : i = a
        · subst hia
          simp only [ha0, ha1, ha2, hj3, Ne.symm ha0, ↓reduceIte, and_self, or_true, and_false,
            hspha]
          field_simp; ring
        · simp [hia, hi0, Ne.symm ha0]
      · simp only [hi0, hj0, false_and, and_false, or_self, ↓reduceIte, zero_add]
        by_cases hi3 : 3 ≤ i.1
        · by_cases hj3 : 3 ≤ j.1
          · simp only [hi3, hj3, and_self, ↓reduceIte, hspha, hb_sph i hi3, hb_sph j hj3]
            by_cases hja : j = a
            · subst hja
              by_cases hia : i = j
              · subst hia; simp only [↓reduceIte]; field_simp
              · simp only [hia, ↓reduceIte]; field_simp; ring
            · have haj : a ≠ j := Ne.symm hja
              by_cases hia : i = a
              · subst hia; simp only [hja, haj, ↓reduceIte]; field_simp; ring
              · by_cases hij : i = j
                · subst hij; simp only [hja, ↓reduceIte]; field_simp; ring
                · simp only [hja, hia, hij, ↓reduceIte]; ring
          · have hja : j ≠ a := fun h => hj3 (h ▸ ha3); have hij : i ≠ j := fun h => hj3 (h ▸ hi3)
            simp [hi3, hj3, hja, hij]
        · have hia : i ≠ a := fun h => hi3 (h ▸ ha3)
          by_cases hjeq : i = j
          · subst hjeq
            simp [hi3, hia]
          · by_cases hja : j = a
            · simp [hi3, hia, hja]
            · simp [hi3, hia, hjeq, hja]
private lemma rc_mD (m : ℕ) {w : ℝ → ℝ}
    (hw : ContDiff ℝ ↑(⊤ : ℕ∞) w) (hw_pos : ∀ θ, 0 < w θ)
    (x : Model 6) (j k : Fin 6) :
    let fp := deriv w (x 0) / (2 * w (x 0))
    let fpp := (deriv (deriv w) (x 0) * w (x 0) - deriv w (x 0) ^ 2) / (2 * w (x 0) ^ 2)
    ricci (mDg m w) x j k = if j = k then
        dBs m x j * (if j = 0 then -2 * lam m ^ 2 - 5 * fpp
           else if j = 1 then -(fpp + 4 * fp ^ 2) + 4 * lam m * fp
           else if j = 2 then -(fpp + 4 * fp ^ 2) - 4 * lam m * fp
           else 2 * (radSq m)⁻¹ - (fpp + 4 * fp ^ 2))
      else 0 := by
  intro fp fpp
  have hfp_d : HasDerivAt (fun s => deriv w s / (2 * w s)) fpp (x 0) := by
    have hd1 : HasDerivAt w (deriv w (x 0)) (x 0) :=
      (hw.differentiable (by simp) (x 0)).hasDerivAt
    have hdw_smooth : ContDiff ℝ ↑(⊤ : ℕ∞) (deriv w) := contDiff_infty.mpr fun k =>
        ((contDiff_succ_iff_deriv (n := (k : WithTop ℕ∞))).mp
          (hw.of_le (by exact_mod_cast (le_top : (k + 1 : ℕ∞) ≤ ⊤)))).2.2
    have hd2 : HasDerivAt (deriv w) (deriv (deriv w) (x 0)) (x 0) :=
      (hdw_smooth.differentiable (by simp) (x 0)).hasDerivAt
    have hne : 2 * w (x 0) ≠ 0 := mul_ne_zero two_ne_zero (hw_pos (x 0)).ne'
    have hinv : HasDerivAt (fun s => (2 * w s)⁻¹)
        (-((2 * w (x 0)) ^ 2)⁻¹ * (2 * deriv w (x 0))) (x 0) :=
      (hasDerivAt_inv hne).comp (x 0) (hd1.const_mul 2)
    have hprod : HasDerivAt (fun s => deriv w s * (2 * w s)⁻¹)
        (deriv (deriv w) (x 0) * (2 * w (x 0))⁻¹ +
          deriv w (x 0) * (-((2 * w (x 0)) ^ 2)⁻¹ * (2 * deriv w (x 0)))) (x 0) :=
      hd2.mul hinv
    have hfn : (fun s => deriv w s / (2 * w s)) = fun s => deriv w s * (2 * w s)⁻¹ := by
      ext s; exact div_eq_mul_inv _ _
    have hv : deriv (deriv w) (x 0) * (2 * w (x 0))⁻¹ +
        deriv w (x 0) * (-((2 * w (x 0)) ^ 2)⁻¹ * (2 * deriv w (x 0))) = fpp := by
      simp only [fpp]; have := (hw_pos (x 0)).ne'; field_simp; ring
    rw [hfn]; exact hv ▸ hprod
  have hfp_cd : ∀ i : Fin 6, cderiv i (fun y : Model 6 => deriv w (y 0) / (2 * w (y 0))) x =
        if i = 0 then fpp else 0 :=
    fun i => coordDeriv_comp_zero i x hfp_d
  have hfp_pm : ∀ (i : Fin 6) (c : ℝ),
      cderiv i (fun y : Model 6 => deriv w (y 0) / (2 * w (y 0)) + c) x =
        if i = 0 then fpp else 0 := fun i c =>
    coordDeriv_comp_zero i x (hfp_d.add_const c)
  have hfp_sub : ∀ (i : Fin 6) (c : ℝ),
      cderiv i (fun y : Model 6 => deriv w (y 0) / (2 * w (y 0)) - c) x =
        if i = 0 then fpp else 0 := fun i c => by
    simpa only [sub_eq_add_neg] using hfp_pm i (-c)
  have hfp_exp : ∀ (i : Fin 6) (c s : ℝ), cderiv i
        (fun y : Model 6 => -(deriv w (y 0) / (2 * w (y 0)) + c) * exp (s * y 0)) x =
        if i = 0 then (-fpp - s * (fp + c)) * exp (s * x 0) else 0 := fun i c s => by
    have he : HasDerivAt (fun t : ℝ => exp (s * t)) (s * exp (s * x 0)) (x 0) := by
      have hc : HasDerivAt (fun t : ℝ => exp (s * t)) (exp (s * x 0) * (s * 1)) (x 0) :=
        (hasDerivAt_exp (s * x 0)).comp (x 0) ((hasDerivAt_id (x 0)).const_mul s)
      have hv : exp (s * x 0) * (s * 1) = s * exp (s * x 0) := by ring
      exact hv ▸ hc
    have hp : HasDerivAt (fun t : ℝ => -(deriv w t / (2 * w t) + c) * exp (s * t))
        (-fpp * exp (s * x 0) + -(fp + c) * (s * exp (s * x 0))) (x 0) :=
      ((hfp_d.add_const c).neg).mul he
    have hv : -fpp * exp (s * x 0) + -(fp + c) * (s * exp (s * x 0)) =
        (-fpp - s * (fp + c)) * exp (s * x 0) := by ring
    exact coordDeriv_comp_zero i x (hv ▸ hp)
  have hfp_exp_sub : ∀ (i : Fin 6) (c s : ℝ), cderiv i
        (fun y : Model 6 => -(deriv w (y 0) / (2 * w (y 0)) - c) * exp (s * y 0)) x =
        if i = 0 then (-fpp - s * (fp - c)) * exp (s * x 0) else 0 := fun i c s => by
    simpa only [sub_eq_add_neg] using hfp_exp i (-c) s
  have hfp_sph : ∀ i : Fin 6, cderiv i
        (fun y : Model 6 => -(deriv w (y 0) / (2 * w (y 0))) * sphFactor m y) x =
        (if i = 0 then -fpp * sphFactor m x else 0) +
          (-2 * fp * sphEta x i * sphFactor m x) := fun i => by
    have hnf : HasFDerivAt (fun y : Model 6 => -(deriv w (y 0) / (2 * w (y 0))))
        (smulRight (epr 0) (-fpp)) x :=
      hasFDerivAt_comp_zero x hfp_d.neg
    have hsd : DifferentiableAt ℝ (sphFactor m) x := by
      have hfn : sphFactor m = fun y => 4 * radSq m * ((1 + sq3 (uSp y)) ^ 2)⁻¹ := by
        ext y; unfold sphFactor; rw [div_eq_mul_inv]
      rw [hfn]
      exact (((hasFDerivAt_one_add_sq3 x).differentiableAt.pow 2).inv
        (pow_ne_zero 2 (q3_p _).ne')).const_mul (4 * radSq m)
    have hp : HasFDerivAt
        (fun y : Model 6 => -(deriv w (y 0) / (2 * w (y 0))) * sphFactor m y) _ x :=
      hnf.mul hsd.hasFDerivAt
    rw [cd_fd i hp]
    change -(deriv w (x 0) / (2 * w (x 0))) * cderiv i (sphFactor m) x +
      sphFactor m x * (((esg i (1 : ℝ) : Model 6) 0) * (-fpp)) = _
    rw [coordDeriv_sphFactor, es6, show deriv w (x 0) / (2 * w (x 0)) = fp from rfl]
    by_cases hi : i = 0
    · subst hi; simp; ring
    · have h0i : (0 : Fin 6) ≠ i := Ne.symm hi
      simp [hi, h0i]; ring
  have hcd_zero : ∀ i : Fin 6, cderiv i (fun _ : Model 6 => (0 : ℝ)) x = 0 := by
    intro i; unfold cderiv coordinateDerivative; simp
  have hcd_neg : ∀ (i : Fin 6) (f : Model 6 → ℝ),
      cderiv i (fun y => -f y) x = -cderiv i f x := fun i f => by
    unfold cderiv coordinateDerivative; change fderiv ℝ (-f) x (esg i 1) = _; rw [fderiv_neg]; rfl
  have hcd_2eta : ∀ (i r : Fin 6), cderiv i (fun y => sphEta y r + sphEta y r - sphEta y r) x =
        cderiv i (fun y => sphEta y r) x := fun i r => by
    congr 1; ext y; ring
  have hcd_0sub : ∀ (i r : Fin 6), cderiv i (fun y => (0 : ℝ) + 0 - sphEta y r) x =
        -cderiv i (fun y => sphEta y r) x := fun i r => by
    simp only [add_zero, zero_sub]; exact hcd_neg i _
  have hcd_l0 : ∀ (i r : Fin 6), cderiv i (fun y => sphEta y r + 0 - 0) x =
        cderiv i (fun y => sphEta y r) x := fun _ _ => by
    simp only [add_zero, sub_zero]
  have hcd_0l : ∀ (i r : Fin 6), cderiv i (fun y => (0 : ℝ) + sphEta y r - 0) x =
        cderiv i (fun y => sphEta y r) x := fun _ _ => by
    simp only [zero_add, sub_zero]
  have hch_eq : ∀ a p q : Fin 6, (fun y => christoffel (mDg m w) y a p q) =
        fun y => chC m w y a p q :=
    fun a p q => funext fun y => ch_mD m hw hw_pos y a p q
  have hterm : ∀ a : Fin 6, curvature (mDg m w) x a a j k = cderiv a (fun y => chC m w y a j k) x -
          cderiv j (fun y => chC m w y a a k) x +
          ∑ b : Fin 6, (chC m w x a a b * chC m w x b j k -
            chC m w x a j b * chC m w x b a k) := fun a => by
    unfold curvature; simp only [hch_eq, ch_mD m hw hw_pos x]
  have hric_sum : ricci (mDg m w) x j k = ∑ a : Fin 6, (cderiv a (fun y => chC m w y a j k) x -
        cderiv j (fun y => chC m w y a a k) x) +
      ∑ a : Fin 6, ∑ b : Fin 6, (chC m w x a a b * chC m w x b j k -
        chC m w x a j b * chC m w x b a k) := by
    unfold ricci; rw [← sum_add_distrib]; exact sum_congr rfl fun a _ => hterm a
  rw [hric_sum]
  have heta : ∀ (i r : Fin 6), 3 ≤ r.1 → cderiv i (fun y => sphEta y r) x = if 3 ≤ i.1 then
          ((if r = i then -2 * (1 + sq3 (uSp x)) else 0) + 4 * x r * x i) / (1 + sq3 (uSp x)) ^ 2
        else 0 := fun i r hr => coordDeriv_sphEta i r x hr
  have h1p : 1 + (x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2) ≠ 0 := (q3_p (uSp x)).ne'
  have hrne : radSq m ≠ 0 := (radSq_pos m).ne'
  have hsq_def : sq3 (uSp x) = x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 := rfl
  have hsim_deriv : ∀ a : Fin 6, cderiv a (fun y => chC m w y a j k) x -
        cderiv j (fun y => chC m w y a a k) x =
      (if a = 0 then
         (if j = k then
            (if j = 0 then fpp
             else if j = 1 then (-fpp + 2 * lam m * (fp - lam m)) * exp (-2 * lam m * x 0)
             else if j = 2 then (-fpp - 2 * lam m * (fp + lam m)) * exp (2 * lam m * x 0)
             else -fpp * sphFactor m x)
          else 0) -
         (if k = 0 ∧ j = 0 then fpp else 0)
       else if a = 1 then
         -(if k = 0 ∧ j = 0 then fpp else 0)
       else if a = 2 then
         -(if k = 0 ∧ j = 0 then fpp else 0)
       else
         (if 3 ≤ j.1 ∧ 3 ≤ k.1 then
            (if k = a then cderiv a (fun y => sphEta y j) x else 0) +
              (if j = a then cderiv a (fun y => sphEta y k) x else 0) -
              (if j = k then cderiv a (fun y => sphEta y a) x else 0)
          else 0) -
         ((if k = 0 ∧ j = 0 then fpp else 0) +
           (if 3 ≤ k.1 then cderiv j (fun y => sphEta y k) x else 0))) := by
    intro a
    by_cases ha0 : a = 0
    · subst ha0; simp only [chC, ↓reduceIte]
      have hsecond : cderiv j
          (fun y : Model 6 => if (0 : Fin 6) = k then deriv w (y 0) / (2 * w (y 0)) else 0) x =
          if k = 0 ∧ j = 0 then fpp else 0 := by
        by_cases hk0 : k = 0
        · subst hk0; simp only [↓reduceIte, true_and, hfp_cd]
        · have h0k : (0 : Fin 6) ≠ k := Ne.symm hk0
          simp only [h0k, hk0, ↓reduceIte, false_and, hcd_zero]
      rw [hsecond]; congr 1
      by_cases hjk : j = k
      · subst hjk; simp only [↓reduceIte]
        by_cases hj0 : j = 0
        · subst hj0; simp only [↓reduceIte, hfp_cd]
        · by_cases hj1 : j = 1
          · subst hj1; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, hfp_exp_sub]; ring
          · by_cases hj2 : j = 2
            · subst hj2; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, hfp_exp]
            · simp only [hj0, hj1, hj2, ↓reduceIte, hfp_sph, sphEta, Fin.val_zero,
                show ¬(3 ≤ (0 : ℕ)) by norm_num, mul_zero, zero_mul, add_zero]
      · simp only [hjk, ↓reduceIte, hcd_zero]
    · by_cases ha1 : a = 1
      · subst ha1
        simp only [chC, Fin.isValue, Fin.reduceEq, ↓reduceIte, false_and, true_and, false_or]
        have h1 : cderiv 1 (fun y : Model 6 =>
              if (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0) then deriv w (y 0) / (2 * w (y 0)) - lam m
              else 0) x = 0 := by
          by_cases h : (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0)
          · simp only [h, ↓reduceIte]; rw [hfp_sub]; simp
          · simp only [h, ↓reduceIte]; exact hcd_zero 1
        have h2 : cderiv j (fun y : Model 6 =>
              if k = 0 then deriv w (y 0) / (2 * w (y 0)) - lam m else 0) x =
            if k = 0 ∧ j = 0 then fpp else 0 := by
          by_cases hk0 : k = 0
          · subst hk0; simp only [↓reduceIte, true_and]; exact hfp_sub j (lam m)
          · simp only [hk0, ↓reduceIte, false_and]; exact hcd_zero j
        rw [h1, h2, zero_sub]
      · by_cases ha2 : a = 2
        · subst ha2
          simp only [chC, Fin.isValue, Fin.reduceEq, ↓reduceIte, false_and, true_and, false_or]
          have h1 : cderiv 2 (fun y : Model 6 =>
                if (j = 0 ∧ k = 2) ∨ (j = 2 ∧ k = 0) then deriv w (y 0) / (2 * w (y 0)) + lam m
                else 0) x = 0 := by
            by_cases h : (j = 0 ∧ k = 2) ∨ (j = 2 ∧ k = 0)
            · simp only [h, ↓reduceIte]; rw [hfp_pm]; simp
            · simp only [h, ↓reduceIte]; exact hcd_zero 2
          have h2 : cderiv j (fun y : Model 6 =>
                if k = 0 then deriv w (y 0) / (2 * w (y 0)) + lam m else 0) x =
              if k = 0 ∧ j = 0 then fpp else 0 := by
            by_cases hk0 : k = 0
            · subst hk0; simp only [↓reduceIte, true_and]; exact hfp_pm j (lam m)
            · simp only [hk0, ↓reduceIte, false_and]; exact hcd_zero j
          rw [h1, h2, zero_sub]
        · have ha3 : 3 ≤ a.1 := by fin_cases a <;> simp_all
          simp only [chC, ha0, ha1, ha2, ha3, ↓reduceIte, false_and, true_and, false_or]; congr 1
          · by_cases hc1 : (j = 0 ∧ k = a) ∨ (j = a ∧ k = 0)
            · have hnot : ¬(3 ≤ j.1 ∧ 3 ≤ k.1) := by
                rcases hc1 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> norm_num
              simp only [hc1, hnot, ↓reduceIte, add_zero, hfp_cd, ha0]
            · simp only [hc1, ↓reduceIte, zero_add]
              by_cases hc2 : 3 ≤ j.1 ∧ 3 ≤ k.1
              · simp only [hc2.1, hc2.2, and_self, ↓reduceIte]
                by_cases hka : k = a
                · subst hka
                  by_cases hja : j = k
                  · subst hja; simp only [↓reduceIte]; rw [hcd_2eta j j]; ring
                  · simp only [hja, ↓reduceIte]; rw [hcd_l0]; ring
                · have hak : a ≠ k := Ne.symm hka
                  by_cases hja : j = a
                  · subst hja; simp only [hka, hak, ↓reduceIte]; rw [hcd_0l]; ring
                  · by_cases hjk : j = k
                    · subst hjk; simp only [hka, ↓reduceIte]; rw [hcd_0sub]; ring
                    · simp only [hka, hja, hjk, ↓reduceIte, add_zero, sub_zero]; exact hcd_zero a
              · simp only [hc2, ↓reduceIte]; exact hcd_zero a
          · by_cases hk0 : k = 0
            · subst hk0; have hnot : ¬(3 ≤ (0 : Fin 6).1) := by norm_num
              simp only [↓reduceIte, hnot, add_zero, true_and]; exact hfp_cd j
            · simp only [hk0, ↓reduceIte, zero_add, false_and]
              by_cases hk3 : 3 ≤ k.1
              · simp only [hk3, ↓reduceIte]
                by_cases hka : k = a
                · subst hka; simp only [↓reduceIte]; exact hcd_2eta j k
                · have hak : a ≠ k := Ne.symm hka
                  simp only [hka, hak, ↓reduceIte]; exact hcd_0l j k
              · simp only [hk3, ↓reduceIte]; exact hcd_zero j
  simp only [hsim_deriv]
  have h012_or_3 : ∀ r : Fin 6, r = 0 ∨ r = 1 ∨ r = 2 ∨ 3 ≤ r.1 := fun r => by
    fin_cases r <;> simp
  have hval3 : (3 : Fin 6).1 = 3 := rfl; have hval4 : (4 : Fin 6).1 = 4 := rfl
  have hval5 : (5 : Fin 6).1 = 5 := rfl; have hge3 : (3 : ℕ) ≤ 3 := by norm_num
  have hge4 : (3 : ℕ) ≤ 4 := by norm_num
  have hge5 : (3 : ℕ) ≤ 5 := by norm_num
  have hlt0 : ¬(3 ≤ (0 : ℕ)) := by norm_num
  have hlt1 : ¬(3 ≤ (1 : ℕ)) := by norm_num
  have hlt2 : ¬(3 ≤ (2 : ℕ)) := by norm_num
  have hcd_s012 : ∀ (i r : Fin 6), ¬(3 ≤ i.1) → 3 ≤ r.1 →
      cderiv i (fun y => sphEta y r) x = 0 := fun i r hi hr => by
    rw [heta i r hr, if_neg hi]
  rcases h012_or_3 j with rfl | rfl | rfl | hj3
  · rcases h012_or_3 k with rfl | rfl | rfl | hk3
    · simp only [Fin.sum_univ_six, chC, show deriv w (x 0) / (2 * w (x 0)) = fp from rfl,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, or_self, or_false,
        false_or, Fin.val_zero, hlt0, dBs]
      ring
    · simp only [Fin.sum_univ_six, chC, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
        and_false, false_and, or_self, or_false, false_or, Fin.val_zero, Fin.val_one, hlt0, hlt1]
      ring
    · simp only [Fin.sum_univ_six, chC, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
        and_false, false_and, or_self, or_false, false_or, Fin.val_zero, Fin.val_two, hlt0, hlt2]
      ring
    · have hcd0k : cderiv 0 (fun y => sphEta y k) x = 0 := hcd_s012 0 k hlt0 hk3
      rcases (isSphIdx_iff k).mp hk3 with rfl | rfl | rfl <;>
      · simp only [Fin.sum_univ_six, chC, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          and_self, and_false, false_and, or_self, or_false, false_or, hcd0k,
          Fin.val_zero, hval3, hval4, hval5, hlt0, hge3, hge4, hge5]
        ring
  · rcases h012_or_3 k with rfl | rfl | rfl | hk3
    · simp only [Fin.sum_univ_six, chC, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
        and_false, false_and, or_self, or_false, false_or, Fin.val_zero, Fin.val_one, hlt0, hlt1]
      ring
    · simp only [Fin.sum_univ_six, chC, show deriv w (x 0) / (2 * w (x 0)) = fp from rfl,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, or_self, or_false,
        false_or, Fin.val_zero, Fin.val_one, hlt0, hlt1, dBs]
      ring
    · simp only [Fin.sum_univ_six, chC, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
        and_false, false_and, or_self, or_false, false_or, Fin.val_one, Fin.val_two, hlt1, hlt2]
      ring
    · have hcd1k : cderiv 1 (fun y => sphEta y k) x = 0 := hcd_s012 1 k hlt1 hk3
      rcases (isSphIdx_iff k).mp hk3 with rfl | rfl | rfl <;>
      · simp only [Fin.sum_univ_six, chC, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          and_self, and_false, false_and, or_self, or_false, false_or, hcd1k,
          Fin.val_zero, Fin.val_one, hval3, hval4, hval5, hlt0, hlt1, hge3, hge4, hge5]
        ring
  · rcases h012_or_3 k with rfl | rfl | rfl | hk3
    · simp only [Fin.sum_univ_six, chC, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
        and_false, false_and, or_self, or_false, false_or, Fin.val_zero, Fin.val_two, hlt0, hlt2]
      ring
    · simp only [Fin.sum_univ_six, chC, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
        and_false, false_and, or_self, or_false, false_or, Fin.val_one, Fin.val_two, hlt1, hlt2]
      ring
    · simp only [Fin.sum_univ_six, chC, show deriv w (x 0) / (2 * w (x 0)) = fp from rfl,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, or_self, or_false,
        false_or, Fin.val_zero, Fin.val_two, hlt0, hlt2, dBs]
      ring
    · have hcd2k : cderiv 2 (fun y => sphEta y k) x = 0 := hcd_s012 2 k hlt2 hk3
      rcases (isSphIdx_iff k).mp hk3 with rfl | rfl | rfl <;>
      · simp only [Fin.sum_univ_six, chC, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          and_self, and_false, false_and, or_self, or_false, false_or, hcd2k,
          Fin.val_zero, Fin.val_two, hval3, hval4, hval5, hlt0, hlt2, hge3, hge4, hge5]
        ring
  · rcases h012_or_3 k with rfl | rfl | rfl | hk3
    · rcases (isSphIdx_iff j).mp hj3 with rfl | rfl | rfl <;>
      · simp only [Fin.sum_univ_six, chC, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          and_self, and_false, false_and, or_self, or_false, false_or,
          Fin.val_zero, hval3, hval4, hval5, hlt0, hge3, hge4, hge5]
        ring
    · rcases (isSphIdx_iff j).mp hj3 with rfl | rfl | rfl <;>
      · simp only [Fin.sum_univ_six, chC, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          and_self, and_false, false_and, or_self, or_false, false_or,
          Fin.val_zero, Fin.val_one, hval3, hval4, hval5, hlt0, hlt1, hge3, hge4, hge5]
        ring
    · rcases (isSphIdx_iff j).mp hj3 with rfl | rfl | rfl <;>
      · simp only [Fin.sum_univ_six, chC, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          and_self, and_false, false_and, or_self, or_false, false_or,
          Fin.val_zero, Fin.val_two, hval3, hval4, hval5, hlt0, hlt2, hge3, hge4, hge5]
        ring
    · set S : ℝ := 1 + sq3 (uSp x); have hSne : S ≠ 0 := (q3_p (uSp x)).ne'
      have hS_expand : x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 = S - 1 := by
        change sq3 (uSp x) = 1 + sq3 (uSp x) - 1; ring
      have hj012 : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 := by
        rcases (isSphIdx_iff j).mp hj3 with rfl | rfl | rfl <;> simp
      have hk012 : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 := by
        rcases (isSphIdx_iff k).mp hk3 with rfl | rfl | rfl <;> simp
      have hsum1 : (∑ a : Fin 6, if a = 0 then
            (if j = k then
               if j = 0 then fpp
               else if j = 1 then (-fpp + 2 * lam m * (fp - lam m)) * exp (-2 * lam m * x 0)
               else if j = 2 then (-fpp - 2 * lam m * (fp + lam m)) * exp (2 * lam m * x 0)
               else -fpp * sphFactor m x
             else 0) - (if k = 0 ∧ j = 0 then fpp else 0)
          else if a = 1 then -(if k = 0 ∧ j = 0 then fpp else 0)
          else if a = 2 then -(if k = 0 ∧ j = 0 then fpp else 0)
          else
            (if 3 ≤ j.1 ∧ 3 ≤ k.1 then
               (if k = a then cderiv a (fun y => sphEta y j) x else 0) +
                 (if j = a then cderiv a (fun y => sphEta y k) x else 0) -
                 (if j = k then cderiv a (fun y => sphEta y a) x else 0)
             else 0) -
            ((if k = 0 ∧ j = 0 then fpp else 0) +
              (if 3 ≤ k.1 then cderiv j (fun y => sphEta y k) x else 0))) =
          (if j = k then -fpp * sphFactor m x + (4 * S + 4) / S ^ 2 else 0) -
            4 * x k * x j / S ^ 2 := by
        have hdj : cderiv j (fun y => sphEta y k) x =
            ((if k = j then -2 * S else 0) + 4 * x k * x j) / S ^ 2 := by
          rw [heta j k hk3, if_pos hj3]
        have hdk : cderiv k (fun y => sphEta y j) x =
            ((if j = k then -2 * S else 0) + 4 * x j * x k) / S ^ 2 := by
          rw [heta k j hj3, if_pos hk3]
        have hd3 : cderiv 3 (fun y => sphEta y 3) x =
            (-2 * S + 4 * x 3 * x 3) / S ^ 2 := by
          simpa using heta 3 3 hge3
        have hd4 : cderiv 4 (fun y => sphEta y 4) x =
            (-2 * S + 4 * x 4 * x 4) / S ^ 2 := by
          simpa using heta 4 4 hge4
        have hd5 : cderiv 5 (fun y => sphEta y 5) x =
            (-2 * S + 4 * x 5 * x 5) / S ^ 2 := by
          simpa using heta 5 5 hge5
        have hsum_k : (if k = 3 then cderiv 3 (fun y => sphEta y j) x else 0) +
            (if k = 4 then cderiv 4 (fun y => sphEta y j) x else 0) +
            (if k = 5 then cderiv 5 (fun y => sphEta y j) x else 0) =
            cderiv k (fun y => sphEta y j) x := by
          rcases (isSphIdx_iff k).mp hk3 with rfl | rfl | rfl <;> simp
        have hsum_j : (if j = 3 then cderiv 3 (fun y => sphEta y k) x else 0) +
            (if j = 4 then cderiv 4 (fun y => sphEta y k) x else 0) +
            (if j = 5 then cderiv 5 (fun y => sphEta y k) x else 0) =
            cderiv j (fun y => sphEta y k) x := by
          rcases (isSphIdx_iff j).mp hj3 with rfl | rfl | rfl <;> simp
        rw [Fin.sum_univ_six]
        simp only [Fin.isValue, Fin.reduceEq, hj012.1, hj012.2.1, hj012.2.2, hk012.1, hj3, hk3,
          and_self, ↓reduceIte, sub_zero, zero_add, neg_zero]
        have hlin : (if j = k then -fpp * sphFactor m x else 0) + 0 + 0 +
              (((if k = 3 then cderiv 3 (fun y => sphEta y j) x else 0) +
                (if j = 3 then cderiv 3 (fun y => sphEta y k) x else 0) -
                (if j = k then cderiv 3 (fun y => sphEta y 3) x else 0)) -
                cderiv j (fun y => sphEta y k) x) +
              (((if k = 4 then cderiv 4 (fun y => sphEta y j) x else 0) +
                (if j = 4 then cderiv 4 (fun y => sphEta y k) x else 0) -
                (if j = k then cderiv 4 (fun y => sphEta y 4) x else 0)) -
                cderiv j (fun y => sphEta y k) x) +
              (((if k = 5 then cderiv 5 (fun y => sphEta y j) x else 0) +
                (if j = 5 then cderiv 5 (fun y => sphEta y k) x else 0) -
                (if j = k then cderiv 5 (fun y => sphEta y 5) x else 0)) -
                cderiv j (fun y => sphEta y k) x) =
            (if j = k then -fpp * sphFactor m x else 0) +
              ((if k = 3 then cderiv 3 (fun y => sphEta y j) x else 0) +
               (if k = 4 then cderiv 4 (fun y => sphEta y j) x else 0) +
               (if k = 5 then cderiv 5 (fun y => sphEta y j) x else 0)) +
              ((if j = 3 then cderiv 3 (fun y => sphEta y k) x else 0) +
               (if j = 4 then cderiv 4 (fun y => sphEta y k) x else 0) +
               (if j = 5 then cderiv 5 (fun y => sphEta y k) x else 0)) -
              3 * cderiv j (fun y => sphEta y k) x -
              (if j = k then
                 cderiv 3 (fun y => sphEta y 3) x + cderiv 4 (fun y => sphEta y 4) x +
                   cderiv 5 (fun y => sphEta y 5) x
               else 0) := by
          by_cases hjk : j = k <;> simp only [hjk, ↓reduceIte] <;> ring1
        rw [hlin, hsum_k, hsum_j, hdj, hdk, hd3, hd4, hd5]
        by_cases hjk : j = k
        · subst hjk; simp only [↓reduceIte]; field_simp; linear_combination -4 * hS_expand
        · have hkj : k ≠ j := Ne.symm hjk; simp only [hjk, hkj, ↓reduceIte]; field_simp; ring
      have hsum2 : (∑ a : Fin 6, ∑ b : Fin 6, (chC m w x a a b * chC m w x b j k -
            chC m w x a j b * chC m w x b a k)) =
          (if j = k then -4 * fp ^ 2 * sphFactor m x - 4 * (S - 1) / S ^ 2 else 0) +
            4 * x k * x j / S ^ 2 := by
        have hchr_sph : ∀ (a p q : Fin 6), 3 ≤ a.1 → 3 ≤ p.1 → 3 ≤ q.1 → chC m w x a p q =
              (if q = a then sphEta x p else 0) + (if p = a then sphEta x q else 0) -
                (if p = q then sphEta x a else 0) := fun a p q ha hp hq => by
          rcases (isSphIdx_iff a).mp ha with rfl | rfl | rfl <;>
            rcases (isSphIdx_iff p).mp hp with rfl | rfl | rfl <;>
            rcases (isSphIdx_iff q).mp hq with rfl | rfl | rfl <;>
            simp [chC, show (3 : ℕ) ≤ 3 ∧ (3 : ℕ) ≤ 4 ∧ (3 : ℕ) ≤ 5 by norm_num]
        have hinner_a : ∀ a : Fin 6, (∑ b : Fin 6, (chC m w x a a b * chC m w x b j k -
              chC m w x a j b * chC m w x b a k)) =
            if a = 0 then 0
            else if a = 1 then (if j = k then -(fp - lam m) * fp * sphFactor m x else 0)
            else if a = 2 then (if j = k then -(fp + lam m) * fp * sphFactor m x else 0)
            else
              (if j = k then -fp ^ 2 * sphFactor m x else 0) +
                (if j = a ∧ a = k then fp ^ 2 * sphFactor m x else 0) +
                ((if k = a then sphEta x a * sphEta x j else 0) +
                  (if j = a then sphEta x a * sphEta x k else 0) -
                  (if j = k then sphEta x a ^ 2 else 0)) -
                (if a = j ∧ a = k then sphEta x a ^ 2 else if a = j then sphEta x j * sphEta x k
                 else if a = k then sphEta x j * sphEta x k
                 else if j = k then
                   (sphEta x 3 ^ 2 + sphEta x 4 ^ 2 + sphEta x 5 ^ 2) - 2 * sphEta x a ^ 2 -
                     sphEta x j ^ 2
                 else -sphEta x j * sphEta x k) := by
          intro a; rw [Fin.sum_univ_six]
          rcases h012_or_3 a with rfl | rfl | rfl | ha3
          · rcases (isSphIdx_iff j).mp hj3 with rfl | rfl | rfl <;>
              rcases (isSphIdx_iff k).mp hk3 with rfl | rfl | rfl <;>
            · simp only [chC, show deriv w (x 0) / (2 * w (x 0)) = fp from rfl,
                Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, or_self,
                or_false, Fin.val_zero, hlt0]
              ring
          · simp only [chC, show deriv w (x 0) / (2 * w (x 0)) = fp from rfl,
              Fin.isValue, Fin.reduceEq, hj012.1, hj012.2.1, hj012.2.2, hk012.1, hk012.2.1,
              hk012.2.2, ↓reduceIte, and_self, and_false, false_and, or_self, false_or]
            by_cases hjk : j = k <;> simp only [hjk, ↓reduceIte] <;> ring1
          · simp only [chC, show deriv w (x 0) / (2 * w (x 0)) = fp from rfl,
              Fin.isValue, Fin.reduceEq, hj012.1, hj012.2.1, hj012.2.2, hk012.1, hk012.2.1,
              hk012.2.2, ↓reduceIte, and_self, and_false, false_and, or_self, false_or]
            by_cases hjk : j = k <;> simp only [hjk, ↓reduceIte] <;> ring1
          · have ha012 : a ≠ 0 ∧ a ≠ 1 ∧ a ≠ 2 := by
              rcases (isSphIdx_iff a).mp ha3 with rfl | rfl | rfl <;> simp
            simp only [ha012.1, ha012.2.1, ha012.2.2, ↓reduceIte, hchr_sph a a 3 ha3 ha3 hge3,
              hchr_sph a a 4 ha3 ha3 hge4,
              hchr_sph a a 5 ha3 ha3 hge5, hchr_sph 3 j k hge3 hj3 hk3,
              hchr_sph 4 j k hge4 hj3 hk3, hchr_sph 5 j k hge5 hj3 hk3,
              hchr_sph a j 3 ha3 hj3 hge3, hchr_sph a j 4 ha3 hj3 hge4,
              hchr_sph a j 5 ha3 hj3 hge5, hchr_sph 3 a k hge3 ha3 hk3,
              hchr_sph 4 a k hge4 ha3 hk3, hchr_sph 5 a k hge5 ha3 hk3]
            have hc0 : chC m w x a a 0 * chC m w x 0 j k - chC m w x a j 0 * chC m w x 0 a k =
                (if j = k then -fp ^ 2 * sphFactor m x else 0) +
                (if j = a ∧ a = k then fp ^ 2 * sphFactor m x else 0) := by
              simp only [chC, show deriv w (x 0) / (2 * w (x 0)) = fp from rfl, Fin.isValue,
                ha012.1, ha012.2.1, ha012.2.2, hj012.1, hj012.2.1, hj012.2.2,
                Fin.val_zero, hlt0, and_false, false_and, false_or, and_true, ↓reduceIte, add_zero]
              by_cases hjk : j = k <;> by_cases hja : j = a <;> by_cases hak : a = k <;>
                simp only [hjk, hja, hak, and_self, and_false, false_and, ↓reduceIte] <;> ring1
            have hc12 : ∀ b : Fin 6, (b = 1 ∨ b = 2) → chC m w x a a b * chC m w x b j k -
                  chC m w x a j b * chC m w x b a k = 0 := by
              rintro b (rfl | rfl) <;>
                simp [chC, ha012.1, ha012.2.1, ha012.2.2, hj012.1, hj012.2.1, hj012.2.2, hk012.1,
                  hk012.2.1, hk012.2.2, hlt1, hlt2]
            rw [hc0, hc12 1 (Or.inl rfl), hc12 2 (Or.inr rfl)]
            rcases (isSphIdx_iff a).mp ha3 with rfl | rfl | rfl <;>
              rcases (isSphIdx_iff j).mp hj3 with rfl | rfl | rfl <;>
              rcases (isSphIdx_iff k).mp hk3 with rfl | rfl | rfl <;>
              simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte] <;>
              ring
        simp only [hinner_a]; have hS_rw : 1 + sq3 (uSp x) = S := rfl
        have heta_sq : sphEta x 3 ^ 2 + sphEta x 4 ^ 2 + sphEta x 5 ^ 2 =
            4 * (S - 1) / S ^ 2 := by
          simp only [sphEta, hval3, hval4, hval5, hge3, hge4, hge5, ↓reduceIte, hS_rw]
          field_simp; linear_combination 4 * hS_expand
        have heta_jk : sphEta x j * sphEta x k = 4 * x k * x j / S ^ 2 := by
          simp only [sphEta, hj3, hk3, ↓reduceIte, hS_rw]; field_simp; ring
        have hcomb : (∑ a : Fin 6, if a = 0 then (0 : ℝ)
            else if a = 1 then (if j = k then -(fp - lam m) * fp * sphFactor m x else 0)
            else if a = 2 then (if j = k then -(fp + lam m) * fp * sphFactor m x else 0)
            else
              (if j = k then -fp ^ 2 * sphFactor m x else 0) +
                (if j = a ∧ a = k then fp ^ 2 * sphFactor m x else 0) +
                ((if k = a then sphEta x a * sphEta x j else 0) +
                  (if j = a then sphEta x a * sphEta x k else 0) -
                  (if j = k then sphEta x a ^ 2 else 0)) -
                (if a = j ∧ a = k then sphEta x a ^ 2 else if a = j then sphEta x j * sphEta x k
                 else if a = k then sphEta x j * sphEta x k
                 else if j = k then
                   (sphEta x 3 ^ 2 + sphEta x 4 ^ 2 + sphEta x 5 ^ 2) - 2 * sphEta x a ^ 2 -
                     sphEta x j ^ 2
                 else -sphEta x j * sphEta x k)) =
            (if j = k then
              -4 * fp ^ 2 * sphFactor m x - (sphEta x 3 ^ 2 + sphEta x 4 ^ 2 + sphEta x 5 ^ 2)
             else 0) + sphEta x j * sphEta x k := by
          rw [Fin.sum_univ_six]
          rcases (isSphIdx_iff j).mp hj3 with rfl | rfl | rfl <;>
            rcases (isSphIdx_iff k).mp hk3 with rfl | rfl | rfl <;>
            simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte] <;>
            ring
        rw [hcomb, heta_sq, heta_jk]
      rw [hsum1, hsum2]
      have hbdj : dBs m x j = 4 * radSq m / S ^ 2 := by
        rcases (isSphIdx_iff j).mp hj3 with rfl | rfl | rfl <;> rfl
      have hsf : sphFactor m x = 4 * radSq m / S ^ 2 := rfl; rw [hbdj, hsf]
      by_cases hjk : j = k
      · simp only [hjk, hk012.1, hk012.2.1, hk012.2.2, ↓reduceIte]; field_simp; ring
      · simp only [hjk, ↓reduceIte]; ring
private noncomputable def ei0 (m : ℕ) (E u : ℝ) : ℝ := rZr m / 6 - 2 * lam m ^ 2 / u + E / u ^ 3
private noncomputable def eiT (m : ℕ) (E u : ℝ) : ℝ := rZr m / 6 - rZr m / (5 * u) - E / (5 * u ^ 3)
private noncomputable def eiS (m : ℕ) (E u : ℝ) : ℝ :=
  rZr m / 6 + (2 * (radSq m)⁻¹ - rZr m / 5) / u - E / (5 * u ^ 3)
private lemma rc_eg (m : ℕ) (t : Time) (p : Mf m)
    {E : ℝ}
    (hham : ∀ θ, (5 / 2 : ℝ) * (deriv (uDl m) θ) ^ 2 + pot (rZr m) (uDl m θ) = E)
    (hode : ∀ θ, -5 * deriv (deriv (uDl m)) θ + rZr m * uDl m θ = rZr m * (uDl m θ) ^ 2) :
    let x := chartAt (Model 6) p p; let θ := x 0 + 1 / 2 + bet m * t.1; let u := uDl m θ
    let up := deriv (uDl m) θ; let g := chartMetric (gFm m t) p
    (∀ j k : Fin 6, j ≠ k → ricci g x j k = 0) ∧
    ricci g x 0 0 = ei0 m E u * g x 0 0 ∧
    ricci g x 1 1 = (eiT m E u + 2 * lam m * up / u ^ 2) * g x 1 1 ∧
    ricci g x 2 2 = (eiT m E u - 2 * lam m * up / u ^ 2) * g x 2 2 ∧
    (∀ j : Fin 6, 3 ≤ j.1 → ricci g x j j = eiS m E u * g x j j) := by
  intro x θ u up g
  have hx : x ∈ (chartAt (Model 6) p).target :=
    (chartAt (Model 6) p).map_source (mem_chart_source (Model 6) p)
  have hev : EventuallyEq (nhds x) g (mDg m (wFm m t)) := by
    filter_upwards [(chartAt (Model 6) p).open_target.mem_nhds hx] with y hy; exact cm_gF m t p hy
  have hric : ∀ j k, ricci g x j k = ricci (mDg m (wFm m t)) x j k := fun j k => ricci_congr hev j k
  have hgx : g x = Matrix.diagonal (fun j : Fin 6 => u * dBs m x j) := hev.self_of_nhds
  have hdw : ∀ s, deriv (wFm m t) s = deriv (uDl m) (s + 1 / 2 + bet m * t.1) := fun s => by
    have h1 := ((uDel_smooth m).differentiable (by simp) (s + 1 / 2 + bet m * t.1)).hasDerivAt
    have h2 : HasDerivAt (fun τ : ℝ => τ + 1 / 2 + bet m * t.1) 1 s :=
      ((hasDerivAt_id s).add_const (1 / 2 : ℝ)).add_const (bet m * t.1)
    have hc : HasDerivAt (wFm m t) (deriv (uDl m) (s + 1 / 2 + bet m * t.1) * 1) s := h1.comp s h2
    rw [mul_one] at hc; exact hc.deriv
  have hdw0 : deriv (wFm m t) (x 0) = up := hdw (x 0)
  have hddw0 : deriv (deriv (wFm m t)) (x 0) = deriv (deriv (uDl m)) θ := by
    rw [funext hdw]
    have hdu : ContDiff ℝ ↑(⊤ : ℕ∞) (deriv (uDl m)) := contDiff_infty.mpr fun k =>
        ((contDiff_succ_iff_deriv (n := (k : WithTop ℕ∞))).mp
          ((uDel_smooth m).of_le (by exact_mod_cast (le_top : (k + 1 : ℕ∞) ≤ ⊤)))).2.2
    have h1 : HasDerivAt (deriv (uDl m)) (deriv (deriv (uDl m)) θ)
        (x 0 + 1 / 2 + bet m * t.1) := (hdu.differentiable (by simp) θ).hasDerivAt
    have h2 : HasDerivAt (fun τ : ℝ => τ + 1 / 2 + bet m * t.1) 1 (x 0) :=
      ((hasDerivAt_id (x 0)).add_const (1 / 2 : ℝ)).add_const (bet m * t.1)
    have hc : HasDerivAt (fun s => deriv (uDl m) (s + 1 / 2 + bet m * t.1))
        (deriv (deriv (uDl m)) θ * 1) (x 0) := by
      simpa only [Function.comp_def] using h1.comp (x 0) h2
    rw [mul_one] at hc; exact hc.deriv
  have hune : u ≠ 0 := (uPos m θ).ne'; have hh := hham θ; have ho := hode θ; simp only [pot] at hh
  have hupp : deriv (deriv (uDl m)) θ = (rZr m / 5) * (u - u ^ 2) := by
    change _ = (rZr m / 5) * (uDl m θ - uDl m θ ^ 2); linarith
  have hup2 : up ^ 2 = (2 / 5 : ℝ) * (E - rZr m * (u ^ 3 / 3 - u ^ 2 / 2)) := by
    change deriv (uDl m) θ ^ 2 = (2 / 5 : ℝ) * (E - rZr m * (uDl m θ ^ 3 / 3 - uDl m θ ^ 2 / 2))
    linarith
  have hrm := fun j k => rc_mD m (wFm_sm m t) (wFm_ps m t) x j k
  have hfw0 : wFm m t (x 0) = u := rfl; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j k hjk; rw [hric, hrm]; simp [hjk]
  · rw [hric, hrm, hgx, Matrix.diagonal_apply_eq]
    simp only [↓reduceIte, hfw0, hdw0, hddw0, hupp, ei0]; field_simp; rw [hup2]; ring
  · rw [hric, hrm, hgx, Matrix.diagonal_apply_eq]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, hfw0, hdw0, hddw0, hupp, eiT]
    field_simp; rw [hup2]; ring
  · rw [hric, hrm, hgx, Matrix.diagonal_apply_eq]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, hfw0, hdw0, hddw0, hupp, eiT]
    field_simp; rw [hup2]; ring
  · intro j hj; have hj' := (isSphIdx_iff j).mp hj; rw [hric, hrm, hgx, Matrix.diagonal_apply_eq]
    rcases hj' with rfl | rfl | rfl <;>
      · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, hfw0, hdw0, hddw0, hupp, eiS]
        field_simp; rw [hup2]; ring
private lemma sc_gF (m : ℕ) (t : Time) (p : Mf m) :
    scalar (chartMetric (gFm m t) p) (chartAt (Model 6) p p) = rZr m := by
  rcases uSpc m with ⟨_, _, E, _, _, _, _, _, _, _, _, _, _, _, hham, hode⟩
  rcases rc_eg m t p hham hode with ⟨hoff, h0, h1, h2, hsph⟩; set x := chartAt (Model 6) p p
  set g := chartMetric (gFm m t) p; set θ := x 0 + 1 / 2 + bet m * t.1; set u := uDl m θ
  have hx : x ∈ (chartAt (Model 6) p).target :=
    (chartAt (Model 6) p).map_source (mem_chart_source (Model 6) p)
  have hgx : g x = Matrix.diagonal (fun i : Fin 6 => u * dBs m x i) := cm_gF m t p hx
  have hinv : (g x)⁻¹ = Matrix.diagonal (fun i : Fin 6 => (u * dBs m x i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hgx, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    exact mul_inv_cancel₀ (mul_ne_zero (uPos m θ).ne' (dBp m x i).ne')
  have hdiag_cancel : ∀ (i : Fin 6) (c : ℝ),
      ricci g x i i = c * g x i i → ((g x)⁻¹) i i * ricci g x i i = c := fun i c hc => by
    have hne : u * dBs m x i ≠ 0 := mul_ne_zero (uPos m θ).ne' (dBp m x i).ne'
    rw [hc, hinv, hgx, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ← mul_assoc,
      mul_comm _ c, mul_assoc, inv_mul_cancel₀ hne, mul_one]
  unfold scalar
  have hsum : ∑ i : Fin 6, ∑ j : Fin 6, ((g x)⁻¹) i j * ricci g x i j =
      ∑ i : Fin 6, ((g x)⁻¹) i i * ricci g x i i := by
    refine sum_congr rfl fun i _ => sum_eq_single i (fun j _ hji => ?_)
      (fun hi => absurd (mem_univ i) hi)
    rw [hoff i j hji.symm, mul_zero]
  rw [hsum, Fin.sum_univ_six, hdiag_cancel 0 _ h0, hdiag_cancel 1 _ h1, hdiag_cancel 2 _ h2,
    hdiag_cancel 3 _ (hsph 3 (by norm_num)),
    hdiag_cancel 4 _ (hsph 4 (by norm_num)),
    hdiag_cancel 5 _ (hsph 5 (by norm_num))]
  simp only [ei0, eiT, eiS, inv_radSq]; have hune : u ≠ 0 := (uPos m θ).ne'; field_simp
  ring
private lemma eg_or (m : ℕ) {umin E u up : ℝ}
    (humin0 : 0 < umin) (humin1 : umin < 1) (hE_neg : E < 0)
    (hE_umin : E = pot (rZr m) umin) (hu_ge : umin ≤ u)
    (hham : (5 / 2 : ℝ) * up ^ 2 + pot (rZr m) u = E) :
    ei0 m E u < eiS m E u ∧
    eiT m E u + 2 * lam m * up / u ^ 2 < eiS m E u ∧
    eiT m E u - 2 * lam m * up / u ^ 2 < eiS m E u ∧
    eiS m E u ≤ eiS m E umin ∧
    (eiS m E u = eiS m E umin ↔ u = umin) ∧
    ei0 m E umin < eiT m E umin ∧
    eiT m E umin < eiS m E umin := by
  have hu0 : 0 < u := lt_of_lt_of_le humin0 hu_ge; have hR := rZ_p m; have hRlam := rZero_ge_lam m
  have hc_pos : 0 < 2 * (radSq m)⁻¹ - rZr m / 5 := by rw [inv_radSq]; linarith [sq_nonneg (lam m)]
  have hgap_s3_0 : 0 < eiS m E u - ei0 m E u := by
    have heq : eiS m E u - ei0 m E u =
        (2 * rZr m / 15 + 8 * lam m ^ 2 / 3) / u + (-6 * E / 5) / u ^ 3 := by
      unfold eiS ei0; rw [inv_radSq]; have hne : u ≠ 0 := hu0.ne'; field_simp; ring
    rw [heq]
    exact add_pos (div_pos (by linarith [sq_nonneg (lam m)]) hu0)
      (div_pos (by linarith) (pow_pos hu0 3))
  have hshift_lt : |lam m * up / u| < (radSq m)⁻¹ := by
    have hup_sq : (lam m * up / u) ^ 2 ≤ lam m ^ 2 * (rZr m / 5) := by
      have h1 : (5 / 2 : ℝ) * up ^ 2 < rZr m * (u ^ 2 / 2) := by
        simp only [pot] at hham; have hu3 : 0 < rZr m * (u ^ 3 / 3) := by positivity
        linarith
      have h2 : (up / u) ^ 2 ≤ rZr m / 5 := by
        rw [div_pow, div_le_iff₀ (sq_pos_of_pos hu0)]; linarith
      rw [mul_div_assoc, mul_pow]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    have hrad_sq : lam m ^ 2 * (rZr m / 5) < ((radSq m)⁻¹) ^ 2 := by
      rw [inv_radSq]; nlinarith [hR, hRlam, sq_nonneg (rZr m - 5 * lam m ^ 2), sq_nonneg (lam m)]
    have hlt_sq : (lam m * up / u) ^ 2 < ((radSq m)⁻¹) ^ 2 := lt_of_le_of_lt hup_sq hrad_sq
    rw [← sq_abs (lam m * up / u)] at hlt_sq
    have hrinv_pos : 0 < (radSq m)⁻¹ := inv_pos.mpr (radSq_pos m)
    nlinarith [abs_nonneg (lam m * up / u)]
  rcases abs_lt.mp hshift_lt with ⟨hsh_lo, hsh_hi⟩
  have hs3_t2p : eiT m E u + 2 * lam m * up / u ^ 2 < eiS m E u := by
    have hdiff : eiS m E u - (eiT m E u + 2 * lam m * up / u ^ 2) =
        (2 / u) * ((radSq m)⁻¹ - lam m * up / u) := by
      unfold eiS eiT; have := hu0.ne'; field_simp; ring
    linarith [mul_pos (div_pos two_pos hu0) (sub_pos.mpr hsh_hi)]
  have hs3_t2m : eiT m E u - 2 * lam m * up / u ^ 2 < eiS m E u := by
    have hdiff : eiS m E u - (eiT m E u - 2 * lam m * up / u ^ 2) =
        (2 / u) * ((radSq m)⁻¹ + lam m * up / u) := by
      unfold eiS eiT; have := hu0.ne'; field_simp; ring
    linarith [mul_pos (div_pos two_pos hu0) (by linarith : 0 < (radSq m)⁻¹ + lam m * up / u)]
  have hs3_anti : ∀ {a b : ℝ}, 0 < a → a < b → eiS m E b < eiS m E a := by
    intro a b ha hab
    have h1 : (2 * (radSq m)⁻¹ - rZr m / 5) / b < (2 * (radSq m)⁻¹ - rZr m / 5) / a :=
      div_lt_div_of_pos_left hc_pos ha hab
    have h2 : -E / (5 * b ^ 3) < -E / (5 * a ^ 3) :=
      div_lt_div_of_pos_left (by linarith) (mul_pos (by norm_num) (pow_pos ha 3))
        (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hab ha.le (by norm_num)) (by norm_num))
    unfold eiS; rw [neg_div] at h2; rw [neg_div] at h2; linarith
  have hs3_le : eiS m E u ≤ eiS m E umin := by
    rcases eq_or_lt_of_le hu_ge with rfl | hlt
    · exact le_rfl
    · exact (hs3_anti humin0 hlt).le
  have hs3_eq : eiS m E u = eiS m E umin ↔ u = umin := by
    refine ⟨fun heq => ?_, fun h => by rw [h]⟩
    rcases eq_or_lt_of_le hu_ge with rfl | hlt
    · rfl
    · exfalso; linarith [hs3_anti humin0 hlt]
  have h0_lt_t2 : ei0 m E umin < eiT m E umin := by
    have hdiff : eiT m E umin - ei0 m E umin =
        (2 * lam m ^ 2 + 2 * rZr m * (1 - umin) / 5) / umin := by
      unfold eiT ei0; rw [hE_umin]; unfold pot
      have := humin0.ne'
      field_simp; ring
    rw [← sub_pos, hdiff]; exact div_pos (by nlinarith [sq_nonneg (lam m)]) humin0
  have ht2_lt_s3 : eiT m E umin < eiS m E umin := by
    have hdiff : eiS m E umin - eiT m E umin = 2 * (radSq m)⁻¹ / umin := by
      unfold eiS eiT; have := humin0.ne'; field_simp; ring
    rw [← sub_pos, hdiff]; exact div_pos (mul_pos two_pos (inv_pos.mpr (radSq_pos m))) humin0
  exact ⟨by linarith, hs3_t2p, hs3_t2m, hs3_le, hs3_eq, h0_lt_t2, ht2_lt_s3⟩

/-! ### Part 4: Finite, strictly positive, constant Riemannian volume along `gFm m` -/

private noncomputable instance (m : ℕ) : MeasurableSpace (Mf m) := borel (Mf m)
private instance (m : ℕ) : BorelSpace (Mf m) := ⟨rfl⟩
private noncomputable instance : MeasurableSpace (Model 6) := borel (Model 6)
private instance : BorelSpace (Model 6) := ⟨rfl⟩
private noncomputable def model6Haus : Measure (Model 6) := Measure.hausdorffMeasure (6 : ℝ)
private noncomputable def riemDist {m : ℕ} (g : SmoothMetric 6 (Mf m)) (p q : Mf m) : ENNReal :=
  open Bundle Manifold in
  let step [RiemannianBundle (TangentSpace I6 (M := Mf m))] :
      ENNReal := riemannianEDist I6 p q
  @step ⟨g.toRiemannianMetric⟩
private noncomputable def rPL {m : ℕ} (g : SmoothMetric 6 (Mf m)) (γ : ℝ → Mf m)
    (a b : ℝ) : ENNReal :=
  open Bundle Manifold in
  let step [RiemannianBundle (TangentSpace I6 (M := Mf m))] :
      ENNReal := pathELength I6 γ a b
  @step ⟨g.toRiemannianMetric⟩
private noncomputable def rEM {m : ℕ} (g : SmoothMetric 6 (Mf m)) :
    { em : EMetricSpace (Mf m) //
      em.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (Mf m)) ∧
      ∀ p q : Mf m, @edist (Mf m) em.toEDist p q = riemDist g p q } :=
  open Bundle in
  let step1 [inst : RiemannianBundle (TangentSpace I6 (M := Mf m))]
      (hc : Continuous fun x : Mf m => Bundle.TotalSpace.mk' (Model 6 →L[ℝ] Model 6 →L[ℝ] ℝ) x
        (inst.g.inner x)) :
      { em : EMetricSpace (Mf m) //
        em.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (Mf m)) ∧
        ∀ p q : Mf m, @edist (Mf m) em.toEDist p q =
          Manifold.riemannianEDist I6 p q } :=
    let step2 [IsContinuousRiemannianBundle (Model 6) (TangentSpace I6 (M := Mf m))] :
        { em : EMetricSpace (Mf m) //
          em.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (Mf m)) ∧
          ∀ p q : Mf m, @edist (Mf m) em.toEDist p q =
            Manifold.riemannianEDist I6 p q } :=
      ⟨EMetricSpace.ofRiemannianMetric I6 (Mf m), rfl, fun _ _ => rfl⟩
    @step2 ⟨inst.g.inner, hc, fun _ _ _ => rfl⟩
  @step1 ⟨g.toRiemannianMetric⟩ g.toContinuousRiemannianMetric.continuous
private noncomputable def rHs {m : ℕ} (g : SmoothMetric 6 (Mf m)) :
    Measure (Mf m) :=
  @Measure.hausdorffMeasure (Mf m) (rEM g).1
    (borel (Mf m)) (@BorelSpace.mk (Mf m) _ (borel (Mf m)) rfl) (6 : ℝ)
private lemma metricVolume_eq_riemHaus {m : ℕ} (g : SmoothMetric 6 (Mf m)) :
    metricVolume g = rHs g Set.univ := rfl
private lemma riemEMetric_edist {m : ℕ} (g : SmoothMetric 6 (Mf m)) (p q : Mf m) :
    @edist (Mf m) (rEM g).1.toEDist p q = riemDist g p q :=
  (rEM g).2.2 p q
private noncomputable def rNm {m : ℕ} (g : SmoothMetric 6 (Mf m)) (p : Mf m)
    (v : TangentSpace I6 p) : ℝ :=
  sqrt (g.inner p v v)
private lemma riemNorm_nonneg {m : ℕ} (g : SmoothMetric 6 (Mf m)) (p : Mf m)
    (v : TangentSpace I6 p) :
    0 ≤ rNm g p v := sqrt_nonneg _
private lemma riemPathLen_eq_lintegral {m : ℕ} (g : SmoothMetric 6 (Mf m)) (γ : ℝ → Mf m)
    (a b : ℝ) :
    rPL g γ a b = ∫⁻ τ in Set.Icc a b, ofR (rNm g (γ τ)
      (mfderiv I1 I6 γ τ 1)) := by
  open Bundle Manifold in
  have step : ∀ [RiemannianBundle (TangentSpace I6 (M := Mf m))],
      (∀ (p : Mf m) (v : TangentSpace I6 p), @inner ℝ _ _ v v = g.inner p v v) →
      pathELength I6 γ a b = ∫⁻ τ in Set.Icc a b, ofR (rNm g (γ τ)
          (mfderiv I1 I6 γ τ 1)) := by
    intro _ hinner; rw [pathELength_eq_lintegral_mfderiv_Icc]
    refine setLIntegral_congr_fun measurableSet_Icc fun τ _ => ?_
    rw [← ofReal_norm]; congr 1
    set vt := mfderiv I1 I6 γ τ 1
    have hsq : ‖vt‖ ^ 2 = g.inner (γ τ) vt vt := by rw [← real_inner_self_eq_norm_sq, hinner]
    rw [rNm, ← hsq, sqrt_sq (norm_nonneg _)]
  exact @step ⟨g.toRiemannianMetric⟩ (fun _ _ => rfl)
private lemma riemDist_le_pathLen {m : ℕ} (g : SmoothMetric 6 (Mf m)) {γ : ℝ → Mf m}
    {a b : ℝ} {p q : Mf m}
    (hγ : ContMDiffOn I1 I6 1 γ (Set.Icc a b))
    (ha : γ a = p) (hb : γ b = q) (hab : a ≤ b) :
    riemDist g p q ≤ rPL g γ a b := by
  open Bundle Manifold in
  have step : ∀ [RiemannianBundle (TangentSpace I6 (M := Mf m))], riemannianEDist I6 p q ≤
        pathELength I6 γ a b := fun [_] =>
    riemannianEDist_le_pathELength hγ ha hb hab
  exact @step ⟨g.toRiemannianMetric⟩
private lemma exists_path_of_riemDist_lt {m : ℕ} (g : SmoothMetric 6 (Mf m)) {p q : Mf m}
    {r : ENNReal} (hr : riemDist g p q < r) :
    ∃ γ : ℝ → Mf m, γ 0 = p ∧ γ 1 = q ∧ ContMDiff I1 I6 1 γ ∧
      rPL g γ 0 1 < r := by
  open Bundle Manifold in
  have step : ∀ [inst : RiemannianBundle (TangentSpace I6 (M := Mf m))],
      Continuous (fun x : Mf m => Bundle.TotalSpace.mk' (Model 6 →L[ℝ] Model 6 →L[ℝ] ℝ) x
        (inst.g.inner x)) →
      riemannianEDist I6 p q < r →
      ∃ γ : ℝ → Mf m, γ 0 = p ∧ γ 1 = q ∧ ContMDiff I1 I6 1 γ ∧
        pathELength I6 γ 0 1 < r := by
    intro inst hc h
    have hcrb : IsContinuousRiemannianBundle (Model 6) (TangentSpace I6 (M := Mf m)) :=
      ⟨inst.g.inner, hc, fun _ _ _ => rfl⟩
    have step2 : ∀ [IsContinuousRiemannianBundle (Model 6) (TangentSpace I6 (M := Mf m))],
        ∃ γ : ℝ → Mf m, γ 0 = p ∧ γ 1 = q ∧ ContMDiff I1 I6 1 γ ∧
          pathELength I6 γ 0 1 < r := fun [_] => by
      rcases exists_lt_locally_constant_of_riemannianEDist_lt h zero_lt_one with
        ⟨γ, h0, h1, hγ, hlen, _, _⟩
      exact ⟨γ, h0, h1, hγ, hlen⟩
    exact @step2 hcrb
  exact @step ⟨g.toRiemannianMetric⟩ g.toContinuousRiemannianMetric.continuous hr
private lemma map_rHs {m : ℕ} (g₁ g₂ : SmoothMetric 6 (Mf m))
    (f : Mf m → Mf m) (U : Set (Mf m)) {η : ENNReal} (hη : 0 < η) {c : ℝ} (hc : 0 < c)
    (hscale : ∀ p ∈ U, ∀ q ∈ U, riemDist g₁ p q ≤ η →
      riemDist g₂ (f p) (f q) ≤ ofR c * riemDist g₁ p q) :
    rHs g₂ (f '' U) ≤ ofR (c ^ 6) * rHs g₁ U := by
  let ed₁ : Set (Mf m) → ENNReal := @Metric.ediam (Mf m) (rEM g₁).1.toPseudoEMetricSpace
  let ed₂ : Set (Mf m) → ENNReal := @Metric.ediam (Mf m) (rEM g₂).1.toPseudoEMetricSpace
  have hpow : ofR c ^ (6 : ℝ) = ofR (c ^ 6) := by
    rw [ENNReal.ofReal_rpow_of_pos hc, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  let em₁ : EMetricSpace (Mf m) := (rEM g₁).1; let em₂ : EMetricSpace (Mf m) := (rEM g₂).1
  have h1 : rHs g₁ U = ⨆ (r : ENNReal) (_ : 0 < r), ⨅ (t : ℕ → Set (Mf m)) (_ : U ⊆ ⋃ n, t n)
        (_ : ∀ n, ed₁ (t n) ≤ r), ∑' n, ⨆ (_ : (t n).Nonempty), ed₁ (t n) ^ (6 : ℝ) :=
    @Measure.hausdorffMeasure_apply (Mf m) em₁ (borel (Mf m))
      (@BorelSpace.mk _ em₁.toUniformSpace.toTopologicalSpace (borel (Mf m))
        ((rEM g₁).2.1.symm ▸ rfl)) (6 : ℝ) U
  have h2 : rHs g₂ (f '' U) =
      ⨆ (r : ENNReal) (_ : 0 < r), ⨅ (t : ℕ → Set (Mf m)) (_ : f '' U ⊆ ⋃ n, t n)
        (_ : ∀ n, ed₂ (t n) ≤ r), ∑' n, ⨆ (_ : (t n).Nonempty), ed₂ (t n) ^ (6 : ℝ) :=
    @Measure.hausdorffMeasure_apply (Mf m) em₂ (borel (Mf m))
      (@BorelSpace.mk _ em₂.toUniformSpace.toTopologicalSpace (borel (Mf m))
        ((rEM g₂).2.1.symm ▸ rfl)) (6 : ℝ) (f '' U)
  rw [h2]; refine iSup₂_le fun r₂ hr₂ => ?_
  have hc_ne0 : ofR c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hc_top : ofR c ≠ ⊤ := ENNReal.ofReal_ne_top; let r₁ : ENNReal := min η (r₂ / ofR c)
  have hr₁ : 0 < r₁ := lt_min hη (ENNReal.div_pos hr₂.ne' hc_top)
  have hcr₁ : ofR c * r₁ ≤ r₂ := by
    calc ofR c * r₁ ≤ ofR c * (r₂ / ofR c) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) bot_le
      _ = r₂ := ENNReal.mul_div_cancel hc_ne0 hc_top
  have hslice : (⨅ (t : ℕ → Set (Mf m)) (_ : U ⊆ ⋃ n, t n) (_ : ∀ n, ed₁ (t n) ≤ r₁),
      ∑' n, ⨆ (_ : (t n).Nonempty), ed₁ (t n) ^ (6 : ℝ)) ≤ rHs g₁ U := by
    rw [h1]; exact le_iSup₂ (f := fun (r : ENNReal) (_ : 0 < r) =>
      ⨅ (t : ℕ → Set (Mf m)) (_ : U ⊆ ⋃ n, t n) (_ : ∀ n, ed₁ (t n) ≤ r), ∑' n,
        ⨆ (_ : (t n).Nonempty), ed₁ (t n) ^ (6 : ℝ)) r₁ hr₁
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hslice bot_le)
  refine le_of_forall_gt_imp_ge_of_dense fun z hz => ?_
  have hc6_ne0 : ofR (c ^ 6) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hc 6)).ne'
  have hlt_d : (⨅ (t : ℕ → Set (Mf m)) (_ : U ⊆ ⋃ n, t n) (_ : ∀ n, ed₁ (t n) ≤ r₁), ∑' n,
      ⨆ (_ : (t n).Nonempty), ed₁ (t n) ^ (6 : ℝ)) < z / ofR (c ^ 6) :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hc6_ne0) (Or.inl ENNReal.ofReal_ne_top)).mpr
      (by rwa [mul_comm])
  simp only [iInf_lt_iff] at hlt_d; rcases hlt_d with ⟨t, hcov, hdiam, htsum⟩
  let t' : ℕ → Set (Mf m) := fun n => f '' (t n ∩ U)
  have hcov' : f '' U ⊆ ⋃ n, t' n := by
    rintro _ ⟨p, hp, rfl⟩; rcases Set.mem_iUnion.mp (hcov hp) with ⟨n, hpn⟩
    exact Set.mem_iUnion.mpr ⟨n, p, ⟨hpn, hp⟩, rfl⟩
  have hdiam_le : ∀ n, ed₂ (t' n) ≤ ofR c * ed₁ (t n) := fun n => by
    let step [PseudoEMetricSpace (Mf m)] := Metric.ediam_le (s := t' n) (d := ofR c * ed₁ (t n))
    refine @step em₂.toPseudoEMetricSpace ?_
    rintro _ ⟨p, ⟨hpt, hpU⟩, rfl⟩ _ ⟨q, ⟨hqt, hqU⟩, rfl⟩
    have hpq : riemDist g₁ p q ≤ ed₁ (t n) := (riemEMetric_edist g₁ p q) ▸
        (let st [PseudoEMetricSpace (Mf m)] := Metric.edist_le_ediam_of_mem (s := t n)
         @st em₁.toPseudoEMetricSpace hpt hqt)
    rw [riemEMetric_edist]
    exact (hscale p hpU q hqU (hpq.trans ((hdiam n).trans (min_le_left _ _)))).trans
      (mul_le_mul_of_nonneg_left hpq bot_le)
  have hdiam' : ∀ n, ed₂ (t' n) ≤ r₂ := fun n =>
    (hdiam_le n).trans ((mul_le_mul_of_nonneg_left (hdiam n) bot_le).trans hcr₁)
  refine iInf₂_le_of_le t' hcov' (iInf_le_of_le hdiam' ?_)
  have hsum_le : (∑' n, ⨆ (_ : (t' n).Nonempty), ed₂ (t' n) ^ (6 : ℝ)) ≤
      ofR (c ^ 6) * ∑' n, ⨆ (_ : (t n).Nonempty), ed₁ (t n) ^ (6 : ℝ) := by
    rw [← ENNReal.tsum_mul_left]; refine ENNReal.tsum_le_tsum fun n => ?_
    by_cases hne : (t' n).Nonempty
    · have hne1 : (t n).Nonempty := by
        rcases hne with ⟨_, p, ⟨hpt, _⟩, _⟩; exact ⟨p, hpt⟩
      simp only [hne, hne1, iSup_pos, ← hpow, ← ENNReal.mul_rpow_of_nonneg _ _
        (show (0 : ℝ) ≤ 6 by norm_num)]
      exact ENNReal.rpow_le_rpow (hdiam_le n) (by norm_num)
    · simp [hne]
  calc (∑' n, ⨆ (_ : (t' n).Nonempty), ed₂ (t' n) ^ (6 : ℝ))
      ≤ ofR (c ^ 6) * (z / ofR (c ^ 6)) := hsum_le.trans (mul_le_mul_of_nonneg_left htsum.le bot_le)
    _ = z := ENNReal.mul_div_cancel hc6_ne0 ENNReal.ofReal_ne_top
private lemma path_le {m : ℕ} (g : SmoothMetric 6 (Mf m)) {W : Set (Mf m)}
    {φ : Mf m → ℝ} {c : ℝ} (hc : 0 < c)
    (hφ_diff : ∀ q ∈ W, ContMDiffAt I6 I1 1 φ q)
    (hφ_lip : ∀ q ∈ W, ∀ v : TangentSpace I6 q, c * (@abs ℝ _ _ (mfderiv I6 I1 φ q v)) ≤ rNm g q v)
    {γ : ℝ → Mf m}
    (hγ : ContMDiff I1 I6 1 γ)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hstay : ∀ s ∈ Set.Icc 0 τ, γ s ∈ W)
    (hlen_top : rPL g γ 0 1 ≠ ⊤) :
    c * |φ (γ τ) - φ (γ 0)| ≤ (rPL g γ 0 1).toReal := by
  have hd : ∀ s ∈ Set.Icc 0 τ, HasDerivAt (φ ∘ γ) (mfderiv I6 I1 φ (γ s)
        (mfderiv I1 I6 γ s 1)) s := by
    intro s hs
    have hcm : ContMDiffAt I1 I1 1 (φ ∘ γ) s := (hφ_diff (γ s) (hstay s hs)).comp s hγ.contMDiffAt
    have hcd : DifferentiableAt ℝ (φ ∘ γ) s :=
      ((contMDiffAt_iff_contDiffAt.mp hcm).differentiableAt one_ne_zero)
    have hmf : (mfderiv I1 I1 (φ ∘ γ) s 1 : ℝ) =
        deriv (φ ∘ γ) s := by
      rw [mfderiv_eq_fderiv, hcd.hasDerivAt.hasFDerivAt.fderiv]
      change (1 : ℝ) * deriv (φ ∘ γ) s = deriv (φ ∘ γ) s; exact one_mul _
    have hcomp := mfderiv_comp (I := I1) (I' := I6) (I'' := I1) s
      ((hφ_diff (γ s) (hstay s hs)).mdifferentiableAt one_ne_zero)
      (hγ.contMDiffAt.mdifferentiableAt one_ne_zero)
    have heq_d : deriv (φ ∘ γ) s = mfderiv I6 I1 φ (γ s)
          (mfderiv I1 I6 γ s 1) := by
      rw [← hmf, hcomp]; rfl
    exact heq_d ▸ hcd.hasDerivAt
  have hcont_d : ContinuousOn (deriv (φ ∘ γ)) (Set.Icc 0 τ) := by
    have hcdOn : ContDiffOn ℝ 1 (φ ∘ γ) (Set.Icc 0 τ) := fun s hs =>
      (contMDiffAt_iff_contDiffAt.mp
        ((hφ_diff (γ s) (hstay s hs)).comp s hγ.contMDiffAt)).contDiffWithinAt
    rcases eq_or_lt_of_le hτ0 with rfl | hpos
    · rw [Set.Icc_self]; exact continuousOn_singleton _ _
    · intro s hs
      have hda : ∀ u ∈ Set.Icc 0 τ, HasDerivWithinAt (φ ∘ γ) (deriv (φ ∘ γ) u)
          (Set.Icc 0 τ) u := fun u hu => (hd u hu).deriv ▸ (hd u hu).hasDerivWithinAt
      have heq : Set.EqOn (derivWithin (φ ∘ γ) (Set.Icc 0 τ)) (deriv (φ ∘ γ)) (Set.Icc 0 τ) :=
        fun u hu => (hda u hu).derivWithin (uniqueDiffOn_Icc hpos u hu)
      exact ((hcdOn.continuousOn_derivWithin (uniqueDiffOn_Icc hpos) le_rfl).congr heq.symm) s hs
  have hint : IntervalIntegrable (deriv (φ ∘ γ)) volume 0 τ := hcont_d.intervalIntegrable_of_Icc hτ0
  have hftc : ∫ s in (0 : ℝ)..τ, deriv (φ ∘ γ) s = φ (γ τ) - φ (γ 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => by
      rw [Set.uIcc_of_le hτ0] at hs; exact (hd s hs).deriv ▸ hd s hs) hint
  have habs_le : |φ (γ τ) - φ (γ 0)| ≤ ∫ s in (0 : ℝ)..τ, |deriv (φ ∘ γ) s| := by
    rw [← hftc]; exact intervalIntegral.abs_integral_le_integral_abs hτ0
  have hpoint : ∀ s ∈ Set.Icc 0 τ, c * |deriv (φ ∘ γ) s| ≤ rNm g (γ s)
        (mfderiv I1 I6 γ s 1) := by
    intro s hs; rw [(hd s hs).deriv]; exact hφ_lip (γ s) (hstay s hs) _
  have hlin : ofR (c * ∫ s in (0 : ℝ)..τ, |deriv (φ ∘ γ) s|) ≤ rPL g γ 0 1 := by
    have hint_c : IntegrableOn (fun s => c * |deriv (φ ∘ γ) s|) (Set.Ioc 0 τ) := by
      simpa only [norm_eq_abs] using
        (hcont_d.norm.const_mul c).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    dsimp only [ofR]
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hτ0,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_c
        (Eventually.of_forall fun s => mul_nonneg hc.le (abs_nonneg _)),
      riemPathLen_eq_lintegral]
    calc ∫⁻ s in Set.Ioc 0 τ, ofR (c * |deriv (φ ∘ γ) s|)
        ≤ ∫⁻ s in Set.Icc 0 τ, ofR (rNm g (γ s)
            (mfderiv I1 I6 γ s 1)) := by
          refine (MeasureTheory.lintegral_mono_set Set.Ioc_subset_Icc_self).trans ?_
          refine MeasureTheory.setLIntegral_mono' measurableSet_Icc fun s hs => ?_
          exact ENNReal.ofReal_le_ofReal (hpoint s hs)
      _ ≤ ∫⁻ s in Set.Icc 0 1, ofR (rNm g (γ s) (mfderiv I1 I6 γ s 1)) :=
          MeasureTheory.lintegral_mono_set (Set.Icc_subset_Icc_right hτ1)
  have hnn : 0 ≤ c * ∫ s in (0 : ℝ)..τ, |deriv (φ ∘ γ) s| :=
    mul_nonneg hc.le (intervalIntegral.integral_nonneg hτ0 fun _ _ => abs_nonneg _)
  calc c * |φ (γ τ) - φ (γ 0)| ≤ c * ∫ s in (0 : ℝ)..τ, |deriv (φ ∘ γ) s| :=
        mul_le_mul_of_nonneg_left habs_le hc.le
    _ = (ofR (c * ∫ s in (0 : ℝ)..τ, |deriv (φ ∘ γ) s|)).toReal := (ENNReal.toReal_ofReal hnn).symm
    _ ≤ (rPL g γ 0 1).toReal := ENNReal.toReal_mono hlen_top hlin
private lemma path_stays_of_closed_trap {m : ℕ} {W K : Set (Mf m)} (hW : IsOpen W)
    (hK : IsClosed K) (hKW : K ⊆ W) {γ : ℝ → Mf m} (hγ : Continuous γ) (h0 : γ 0 ∈ W)
    (htrap : ∀ τ ∈ Set.Icc (0 : ℝ) 1, (∀ s ∈ Set.Icc 0 τ, γ s ∈ W) → γ τ ∈ K) :
    ∀ τ ∈ Set.Icc (0 : ℝ) 1, γ τ ∈ W := by
  let bad : Set ℝ := { τ ∈ Set.Icc (0 : ℝ) 1 | γ τ ∉ W }
  by_contra hall
  have hne : bad.Nonempty := by
    by_contra hemp
    refine hall fun τ hτI => ?_
    by_contra hτW
    exact hemp ⟨τ, hτI, hτW⟩
  have hbdd : BddBelow bad := ⟨0, fun _ h => h.1.1⟩
  have hclosed_bad : IsClosed bad := isClosed_Icc.inter (hW.isClosed_compl.preimage hγ)
  let τ₀ := sInf bad; have hτ₀_mem : τ₀ ∈ bad := hclosed_bad.csInf_mem hne hbdd
  have hτ₀_pos : 0 < τ₀ := lt_of_le_of_ne hτ₀_mem.1.1 (fun heq => hτ₀_mem.2 (heq ▸ h0))
  have hprev : ∀ s ∈ Set.Ico 0 τ₀, γ s ∈ K := by
    intro s hs; refine htrap s ⟨hs.1, hs.2.le.trans hτ₀_mem.1.2⟩ fun u hu => ?_
    by_contra huW
    have hle : τ₀ ≤ u := csInf_le hbdd ⟨⟨hu.1, hu.2.trans (hs.2.le.trans hτ₀_mem.1.2)⟩, huW⟩
    linarith [hu.2, hs.2]
  have hseq : Tendsto (fun n : ℕ => τ₀ * (1 - 1 / ((n : ℝ) + 2)))
      atTop (nhds τ₀) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
      have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (Filter.tendsto_add_atTop_nat 1)
      refine h0.congr fun n => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    simpa using (h1.const_sub 1).const_mul τ₀
  have hmem_seq : ∀ n : ℕ, γ (τ₀ * (1 - 1 / ((n : ℝ) + 2))) ∈ K := fun n => by
    apply hprev
    have hd : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hq_pos : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
    have hq_lt : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
    exact ⟨by nlinarith, by nlinarith⟩
  have hτ₀_K : γ τ₀ ∈ K :=
    hK.mem_of_tendsto (hγ.continuousAt.tendsto.comp hseq) (Eventually.of_forall hmem_seq)
  exact hτ₀_mem.2 (hKW hτ₀_K)
private lemma sym_lip {m : ℕ} (g : SmoothMetric 6 (Mf m)) (p : Mf m) :
    ∃ (ρ : ℝ) (K : NNReal), 0 < ρ ∧ ρ ≤ 1 / 8 ∧
      closedBall (chartAt (Model 6) p p) ρ ⊆ (chartAt (Model 6) p).target ∧
      @LipschitzOnWith (Model 6) (Mf m) _ (rEM g).1.toPseudoEMetricSpace K
        (chartAt (Model 6) p).symm (closedBall (chartAt (Model 6) p p) ρ) := by
  open Bundle Manifold in
  have step : ∀ [inst : RiemannianBundle (TangentSpace I6 (M := Mf m))],
      Continuous (fun x : Mf m => Bundle.TotalSpace.mk' (Model 6 →L[ℝ] Model 6 →L[ℝ] ℝ) x
        (inst.g.inner x)) →
      ∃ (ρ : ℝ) (K : NNReal), 0 < ρ ∧ ρ ≤ 1 / 8 ∧
        closedBall (chartAt (Model 6) p p) ρ ⊆ (chartAt (Model 6) p).target ∧
        ∀ y₁ ∈ closedBall (chartAt (Model 6) p p) ρ, ∀ y₂ ∈ closedBall (chartAt (Model 6) p p) ρ,
            riemannianEDist I6 ((chartAt (Model 6) p).symm y₁) ((chartAt (Model 6) p).symm y₂) ≤
            (K : ENNReal) * edist y₁ y₂ := by
    intro inst hc
    have hcrb : IsContinuousRiemannianBundle (Model 6) (TangentSpace I6 (M := Mf m)) :=
      ⟨inst.g.inner, hc, fun _ _ _ => rfl⟩
    let e := chartAt (Model 6) p; let x₀ := e p
    have hK' : ∃ K : NNReal, ∀ᶠ y in nhds x₀, ∀ v : Model 6, ‖mfderiv I6 I6
            e.symm y v‖ₑ ≤ (K : ENNReal) * ‖v‖ₑ := by
      have hstep : ∀ [IsContinuousRiemannianBundle (Model 6) (TangentSpace I6 (M := Mf m))],
          ∃ K : NNReal, ∀ᶠ y in nhds x₀, ∀ v : Model 6, ‖mfderiv I6 I6
              e.symm y v‖ₑ ≤ (K : ENNReal) * ‖v‖ₑ := fun [_] => by
        rcases eventually_enorm_mfderivWithin_symm_extChartAt_lt I6 p with ⟨K, _, hK⟩
        have hK0 : ∀ᶠ y : Model 6 in nhds x₀, ∀ v : Model 6, ‖mfderiv I6 I6
              e.symm y v‖ₑ ≤ (K : ENNReal) * ‖v‖ₑ := by
          have hx₀_eq : extChartAt I6 p p = x₀ := rfl
          have hrng : Set.range I6 = Set.univ := Set.range_id
          rw [hx₀_eq, hrng, nhdsWithin_univ] at hK; refine hK.mono fun y hy v => ?_
          have h1 := (ContinuousLinearMap.le_opENorm _ v).trans
            (mul_le_mul_of_nonneg_right hy.le bot_le)
          have h2 : ‖mfderiv I6 I6 e.symm y v‖ₑ = ‖mfderivWithin I6 I6
                (extChartAt I6 p).symm Set.univ y v‖ₑ := by
            simp only [mfderivWithin_univ, extChartAt, OpenPartialHomeomorph.extend_coe_symm,
              modelWithCornersSelf_coe_symm, Function.comp_id, e]; rfl
          exact h2.trans_le h1
        exact ⟨K, hK0⟩
      exact @hstep hcrb
    rcases hK' with ⟨K, hK'⟩
    have htgt : e.target ∈ nhds x₀ := e.open_target.mem_nhds (e.map_source (mem_chart_source _ p))
    rcases Metric.mem_nhds_iff.mp (Filter.inter_mem htgt hK') with ⟨r, hr, hsub⟩
    let ρ : ℝ := min (r / 2) (1 / 8); have hρ : 0 < ρ := lt_min (half_pos hr) (by norm_num)
    have hρ_lt : ρ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    have hcb_ball : closedBall x₀ ρ ⊆ ball x₀ r := Metric.closedBall_subset_ball hρ_lt
    refine ⟨ρ, K, hρ, min_le_right _ _, fun y hy => (hsub (hcb_ball hy)).1, ?_⟩
    intro y₁ hy₁ y₂ hy₂; let η : ℝ → Model 6 := fun τ => (1 - τ) • y₁ + τ • y₂
    have hη_mem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, η τ ∈ ball x₀ r := fun τ hτ =>
      hcb_ball ((convex_closedBall x₀ ρ) hy₁ hy₂ (sub_nonneg.mpr hτ.2) hτ.1 (by ring))
    have hη_deriv : ∀ τ : ℝ, HasDerivAt η (y₂ - y₁) τ := fun τ => by
      have h1 : HasDerivAt (fun s : ℝ => (1 - s) • y₁) (-(1 : ℝ) • y₁) τ :=
        ((hasDerivAt_id τ).const_sub 1).smul_const y₁
      have h2 : HasDerivAt (fun s : ℝ => s • y₂) ((1 : ℝ) • y₂) τ := (hasDerivAt_id τ).smul_const y₂
      have hv : -(1 : ℝ) • y₁ + (1 : ℝ) • y₂ = y₂ - y₁ := by simp [sub_eq_add_neg, add_comm]
      exact hv ▸ h1.add h2
    have hη_smooth : ContDiff ℝ 1 η := ((contDiff_const.sub contDiff_id).smul contDiff_const).add
        (contDiff_id.smul contDiff_const)
    have h1top : (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
    have hγ_cmd : ContMDiffOn I1 I6 1 (e.symm ∘ η) (Set.Icc 0 1) := fun τ hτ =>
      (((contMDiffOn_chart_symm (I := I6) (n := ↑(⊤ : ℕ∞)) (x := p)).contMDiffAt
        (e.open_target.mem_nhds (hsub (hη_mem τ hτ)).1)).of_le h1top).comp_contMDiffWithinAt τ
        (hη_smooth.contMDiff.contMDiffAt.contMDiffWithinAt)
    have h0 : (e.symm ∘ η) 0 = e.symm y₁ := by simp [η]
    have h1 : (e.symm ∘ η) 1 = e.symm y₂ := by simp [η]
    refine (riemannianEDist_le_pathELength hγ_cmd h0 h1 zero_le_one).trans ?_
    rw [pathELength_eq_lintegral_mfderiv_Icc]
    have hbound : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖mfderiv I1 I6
          (e.symm ∘ η) τ 1‖ₑ ≤ (K : ENNReal) * edist y₁ y₂ := by
      intro τ hτ
      have hde : MDifferentiableAt I6 I6 e.symm (η τ) := (((contMDiffOn_chart_symm (I := I6)
          (n := ↑(⊤ : ℕ∞)) (x := p)).contMDiffAt
          (e.open_target.mem_nhds (hsub (hη_mem τ hτ)).1)).of_le h1top).mdifferentiableAt
          one_ne_zero
      have hdη : MDifferentiableAt I1 I6 η τ :=
        hη_smooth.contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero
      rw [mfderiv_comp τ hde hdη, coe_comp, Function.comp_apply]
      have hdη1 : (show Model 6 from mfderiv I1 I6 η τ 1) =
          y₂ - y₁ := by
        rw [mfderiv_eq_fderiv, (hη_deriv τ).hasFDerivAt.fderiv]
        change (1 : ℝ) • (y₂ - y₁) = y₂ - y₁; exact one_smul _ _
      have harg : mfderiv I6 I6 e.symm (η τ) (mfderiv I1 I6 η τ 1) = mfderiv I6 I6
            e.symm (η τ) (y₂ - y₁) := congrArg _ hdη1
      dsimp only [Function.comp_apply]; rw [harg]
      calc ‖mfderiv I6 I6
              e.symm (η τ) (y₂ - y₁)‖ₑ
          ≤ (K : ENNReal) * ‖y₂ - y₁‖ₑ := (hsub (hη_mem τ hτ)).2 (y₂ - y₁)
        _ = (K : ENNReal) * edist y₁ y₂ := by rw [edist_comm y₁ y₂, edist_eq_enorm_sub]
    calc ∫⁻ τ in Set.Icc (0 : ℝ) 1, ‖mfderiv I1
            I6 (e.symm ∘ η) τ 1‖ₑ
        ≤ ∫⁻ _ in Set.Icc (0 : ℝ) 1, (K : ENNReal) * edist y₁ y₂ :=
          MeasureTheory.setLIntegral_mono' measurableSet_Icc hbound
      _ = (K : ENNReal) * edist y₁ y₂ := by simp [Real.volume_Icc]
  rcases @step ⟨g.toRiemannianMetric⟩ g.toContinuousRiemannianMetric.continuous with
    ⟨ρ, K, hρ, hρ8, hcb, hlip⟩
  refine ⟨ρ, K, hρ, hρ8, hcb, fun y₁ hy₁ y₂ hy₂ => ?_⟩
  rw [riemEMetric_edist]; exact hlip y₁ hy₁ y₂ hy₂
private lemma model6_hausdorff_isAddHaar : model6Haus.IsAddHaarMeasure := by
  have hfin : (Module.finrank ℝ (Model 6) : ℝ) = 6 := by simp
  unfold model6Haus; rw [← hfin]
  infer_instance
private lemma model6_hausdorff_hyperplane_zero (y₀ : Model 6) (r c : ℝ) :
    model6Haus { y ∈ closedBall y₀ r | y 0 = c } = 0 := by
  let μ : Measure (Model 6) := model6Haus
  have hhaar : μ.IsAddHaarMeasure := model6_hausdorff_isAddHaar
  let S : Set (Model 6) := { y ∈ closedBall y₀ r | y 0 = c }
  have hS_meas : MeasurableSet S := measurableSet_closedBall.inter (isClosed_eq (epr 0).continuous
        continuous_const).measurableSet
  let v : ℕ → Model 6 := fun n => esg 0 (1 / ((n : ℝ) + 2))
  let T : ℕ → Set (Model 6) := fun n => (fun y => y + v n) '' S
  have hT_meas : ∀ n, MeasurableSet (T n) := fun n => by
    have heq : T n = (fun y => y + (-v n)) ⁻¹' S := by ext y; simp [T]
    rw [heq]; exact hS_meas.preimage (continuous_id.add continuous_const).measurable
  have hT_disj : Pairwise (Function.onFun Disjoint T) := by
    intro i j hij; refine Set.disjoint_left.mpr ?_
    rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩; have h0 := congrArg (fun z : Model 6 => z 0) heq
    simp only [PiLp.add_apply, v, PiLp.single_apply, ↓reduceIte, hy₁.2, hy₂.2, add_right_inj,
      one_div, inv_inj] at h0
    have hnat : (i : ℝ) = (j : ℝ) := by linarith
    exact hij (Nat.cast_injective hnat)
  have hT_sub : (⋃ n, T n) ⊆ closedBall y₀ (max r 0 + 1) := by
    rintro _ ⟨_, ⟨n, rfl⟩, y, hy, rfl⟩; rw [Metric.mem_closedBall, dist_eq_norm]
    have hvn : ‖v n‖ ≤ 1 := by
      simp only [v, PiLp.norm_single, norm_eq_abs,
        abs_of_pos (show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity)]
      rw [div_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n])]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hyr : ‖y - y₀‖ ≤ max r 0 := (Metric.mem_closedBall.mp hy.1).trans (le_max_left r 0)
    calc ‖y + v n - y₀‖ = ‖(y - y₀) + v n‖ := by congr 1; abel1
      _ ≤ ‖y - y₀‖ + ‖v n‖ := norm_add_le _ _
      _ ≤ max r 0 + 1 := add_le_add hyr hvn
  have hT_eq : ∀ n, μ (T n) = μ S := fun n => by
    have heq : T n = (fun y => y + (-v n)) ⁻¹' S := by ext y; simp [T]
    have hinv := hhaar.toIsAddLeftInvariant
    have h1 : (fun y : Model 6 => y + (-v n)) = fun y => (-v n) + y := funext (add_comm · _)
    rw [heq, h1, MeasureTheory.measure_preimage_add]
  have hfin : (∑' n : ℕ, μ S) < ⊤ := by
    calc (∑' n : ℕ, μ S) = ∑' n : ℕ, μ (T n) := by simp only [hT_eq]
      _ = μ (⋃ n, T n) := (MeasureTheory.measure_iUnion hT_disj hT_meas).symm
      _ ≤ μ (closedBall y₀ (max r 0 + 1)) := MeasureTheory.measure_mono hT_sub
      _ < ⊤ := @IsCompact.measure_lt_top _ _ _ μ hhaar.toIsFiniteMeasureOnCompacts _
          (isCompact_closedBall y₀ _)
  by_contra hne
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hne] at hfin; exact lt_irrefl ⊤ hfin
private lemma riemHaus_univ_lt_top {m : ℕ} (g : SmoothMetric 6 (Mf m)) :
    rHs g Set.univ < ⊤ := by
  have hhaar := model6_hausdorff_isAddHaar
  choose ρ K hρ _ hsub hlip using fun p : Mf m => sym_lip g p
  let U : Mf m → Set (Mf m) := fun p =>
    (chartAt (Model 6) p).symm '' ball (chartAt (Model 6) p p) (ρ p)
  have hU_open : ∀ p, IsOpen (U p) := fun p => by
    have hball_sub : ball (chartAt (Model 6) p p) (ρ p) ⊆ (chartAt (Model 6) p).target :=
      ball_subset_closedBall.trans (hsub p)
    have heq : U p = (chartAt (Model 6) p).source ∩
        (chartAt (Model 6) p) ⁻¹' ball (chartAt (Model 6) p p) (ρ p) := by
      ext q; constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(chartAt (Model 6) p).map_target (hball_sub hy), by
          simp only [Set.mem_preimage, (chartAt (Model 6) p).right_inv (hball_sub hy)]; exact hy⟩
      · rintro ⟨hq, hqb⟩; exact ⟨chartAt (Model 6) p q, hqb, (chartAt (Model 6) p).left_inv hq⟩
    rw [heq]
    exact (chartAt (Model 6) p).continuousOn.isOpen_inter_preimage
      (chartAt (Model 6) p).open_source isOpen_ball
  have hcov : (Set.univ : Set (Mf m)) ⊆ ⋃ p : Mf m, U p := fun p _ =>
    Set.mem_iUnion.mpr ⟨p, chartAt (Model 6) p p, mem_ball_self (hρ p),
      (chartAt (Model 6) p).left_inv (mem_chart_source _ p)⟩
  rcases isCompact_univ.elim_finite_subcover U hU_open hcov with ⟨F, hF⟩
  have hpiece : ∀ p : Mf m, rHs g ((chartAt (Model 6) p).symm ''
        closedBall (chartAt (Model 6) p p) (ρ p)) < ⊤ := fun p => by
    have himg : rHs g ((chartAt (Model 6) p).symm '' closedBall (chartAt (Model 6) p p) (ρ p)) ≤
        (K p : ENNReal) ^ (6 : ℝ) * model6Haus (closedBall (chartAt (Model 6) p p) (ρ p)) :=
      @LipschitzOnWith.hausdorffMeasure_image_le (Model 6) (Mf m) _ (rEM g).1 _ _ (borel (Mf m))
        (@BorelSpace.mk _ (rEM g).1.toUniformSpace.toTopologicalSpace
          (borel (Mf m)) ((rEM g).2.1.symm ▸ rfl)) _ _ _
        (hlip p) (6 : ℝ) (by norm_num)
    refine lt_of_le_of_lt himg (ENNReal.mul_lt_top ?_ ?_)
    · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.coe_ne_top
    · exact @IsCompact.measure_lt_top _ _ _ _ hhaar.toIsFiniteMeasureOnCompacts _
        (isCompact_closedBall _ _)
  calc rHs g Set.univ
      ≤ rHs g (⋃ p ∈ F, U p) := MeasureTheory.measure_mono hF
    _ ≤ ∑ p ∈ F, rHs g (U p) := MeasureTheory.measure_biUnion_finset_le F U
    _ < ⊤ := ENNReal.sum_lt_top.mpr fun p _ =>
        lt_of_le_of_lt (MeasureTheory.measure_mono (Set.image_mono ball_subset_closedBall))
          (hpiece p)
private def slice (m : ℕ) (c : ℝ) : Set (Mf m) :=
  { p | p.1 ∈ sMk m '' { x : ℝ × ℝ × ℝ | x.1 = c } }
private lemma riemHaus_slice_zero {m : ℕ} (g : SmoothMetric 6 (Mf m)) (c : ℝ) :
    rHs g (slice m c) = 0 := by
  choose ρ K hρ _ hsub hlip using fun p : Mf m => sym_lip g p
  let B : Mf m → Set (Mf m) := fun p =>
    (chartAt (Model 6) p).symm '' closedBall (chartAt (Model 6) p p) (ρ p)
  let U : Mf m → Set (Mf m) := fun p =>
    (chartAt (Model 6) p).symm '' ball (chartAt (Model 6) p p) (ρ p)
  have hU_open : ∀ p, IsOpen (U p) := fun p => by
    have hball_sub : ball (chartAt (Model 6) p p) (ρ p) ⊆ (chartAt (Model 6) p).target :=
      ball_subset_closedBall.trans (hsub p)
    have heq : U p = (chartAt (Model 6) p).source ∩
        (chartAt (Model 6) p) ⁻¹' ball (chartAt (Model 6) p p) (ρ p) := by
      ext q; constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(chartAt (Model 6) p).map_target (hball_sub hy), by
          simp only [Set.mem_preimage, (chartAt (Model 6) p).right_inv (hball_sub hy)]; exact hy⟩
      · rintro ⟨hq, hqb⟩; exact ⟨chartAt (Model 6) p q, hqb, (chartAt (Model 6) p).left_inv hq⟩
    rw [heq]
    exact (chartAt (Model 6) p).continuousOn.isOpen_inter_preimage
      (chartAt (Model 6) p).open_source isOpen_ball
  rcases isCompact_univ.elim_finite_subcover U hU_open (fun p _ =>
    Set.mem_iUnion.mpr ⟨p, chartAt (Model 6) p p, mem_ball_self (hρ p),
      (chartAt (Model 6) p).left_inv (mem_chart_source _ p)⟩) with ⟨F, hF⟩
  have hpiece : ∀ p : Mf m, rHs g (slice m c ∩ B p) = 0 := fun p => by
    let cb := closedBall (chartAt (Model 6) p p) (ρ p)
    have hinc : slice m c ∩ B p ⊆
        ⋃ k : ℤ, (chartAt (Model 6) p).symm '' { y ∈ cb | y 0 = c + (k : ℝ) } := by
      rintro q ⟨⟨x, hxc, hxq⟩, y, hy, rfl⟩; rcases chart_mem_atlas (Model 6) p with ⟨b, s, hb⟩
      have hsol : sMk m x = sMk m (uSl y) := by simpa only [hb, mCs] using hxq
      rcases Quotient.exact (s := sRl m) hsol with ⟨⟨k, p1, q1⟩, hact⟩
      have hy0 : y 0 = c + (k : ℝ) := by
        have h1 : x.1 + (k : ℝ) = y 0 := congrArg Prod.fst hact; rw [hxc] at h1; exact h1.symm
      exact Set.mem_iUnion.mpr ⟨k, y, ⟨hy, hy0⟩, rfl⟩
    refine le_antisymm ((MeasureTheory.measure_mono hinc).trans ?_) bot_le
    refine (MeasureTheory.measure_iUnion_le _).trans ?_
    have hzk : ∀ k : ℤ,
        rHs g ((chartAt (Model 6) p).symm '' { y ∈ cb | y 0 = c + (k : ℝ) }) = 0 := fun k => by
      have hlip_k : @LipschitzOnWith (Model 6) (Mf m) _
          (rEM g).1.toPseudoEMetricSpace (K p) (chartAt (Model 6) p).symm
          { y ∈ cb | y 0 = c + (k : ℝ) } :=
        fun y₁ hy₁ y₂ hy₂ => hlip p hy₁.1 hy₂.1
      have himg : rHs g ((chartAt (Model 6) p).symm '' { y ∈ cb | y 0 = c + (k : ℝ) }) ≤
          (K p : ENNReal) ^ (6 : ℝ) * model6Haus { y ∈ cb | y 0 = c + (k : ℝ) } :=
        @LipschitzOnWith.hausdorffMeasure_image_le (Model 6) (Mf m) _
          (rEM g).1 _ _ (borel (Mf m))
          (@BorelSpace.mk _ (rEM g).1.toUniformSpace.toTopologicalSpace
            (borel (Mf m)) ((rEM g).2.1.symm ▸ rfl)) _ _ _
          hlip_k (6 : ℝ) (by norm_num)
      rw [model6_hausdorff_hyperplane_zero, mul_zero] at himg; exact le_antisymm himg bot_le
    simp [hzk]
  have hcov_s : slice m c ⊆ ⋃ p ∈ F, (slice m c ∩ B p) := fun q hq => by
    rcases Set.mem_iUnion₂.mp (hF (Set.mem_univ q)) with ⟨p, hpF, hqU⟩
    exact Set.mem_iUnion₂.mpr ⟨p, hpF, hq, Set.image_mono ball_subset_closedBall hqU⟩
  refine le_antisymm ((MeasureTheory.measure_mono hcov_s).trans ?_) bot_le
  refine (MeasureTheory.measure_biUnion_finset_le F _).trans ?_
  simp [hpiece]
private lemma rNm_ch (m : ℕ) (w : ℝ → ℝ)
    (hw_smooth : ContDiff ℝ ↑(⊤ : ℕ∞) w) (hw_per : ∀ θ, w (θ + 1) = w θ)
    (hw_pos : ∀ θ, 0 < w θ) (p q : Mf m) (hq : q ∈ (chartAt (Model 6) p).source)
    (v : TangentSpace I6 q) :
    let ep := chartAt (Model 6) p; let w' : Model 6 := mfderiv I6 I6 ep q v
    rNm (mkD m w hw_smooth hw_per hw_pos) q v =
      sqrt (w (ep q 0) * ∑ i : Fin 6, w' i ^ 2 * dBs m (ep q) i) := by
  intro ep w'
  have hw_zper : ∀ (θ : ℝ) (k : ℤ), w (θ + (k : ℝ)) = w θ := fun θ k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      push_cast; rw [show θ + ((n : ℝ) + 1) = (θ + (n : ℝ)) + 1 by ring, hw_per]; simpa using ih
    | pred n ih =>
      push_cast; rw [← hw_per (θ + (-(n : ℝ) - 1)),
        show θ + (-(n : ℝ) - 1) + 1 = θ + (-(n : ℝ)) by ring]; simpa using ih
  let eq := chartAt (Model 6) q; have hy : ep q ∈ ep.target := ep.map_source hq
  have hinv_v : mfderiv I6 I6
      ep.symm (ep q) w' = v := by
    have hd1 : MDifferentiableAt I6 I6 ep.symm (ep q) :=
      ((contMDiffOn_chart_symm (I := I6) (n := ↑(⊤ : ℕ∞)) (x := p)).contMDiffAt
        (ep.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt I6 I6 ep q :=
      ((contMDiffOn_chart (I := I6) (n := ↑(⊤ : ℕ∞)) (x := p)).contMDiffAt
        (ep.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp q hd1 hd2
    have hev : (ep.symm ∘ ep : Mf m → Mf m) =ᶠ[nhds q] id := by
      filter_upwards [ep.open_source.mem_nhds hq] with r hr; exact ep.left_inv hr
    have hid : mfderiv I6 I6
        (ep.symm ∘ ep) q = ContinuousLinearMap.id ℝ _ := by
      rw [hev.mfderiv_eq]; exact mfderiv_id
    exact congrArg (fun L => L v) (hcomp.symm.trans hid)
  have hmem : ep q ∈ (ep.symm.trans eq).source := by
    refine ⟨hy, ?_⟩
    change ep.symm (ep q) ∈ eq.source; rw [ep.left_inv hq]; exact mem_chart_source _ q
  rcases chart_mem_atlas (Model 6) p with ⟨bp, sp, hbp⟩
  rcases chart_mem_atlas (Model 6) q with ⟨bq, sq', hbq⟩
  have hmem' : ep q ∈ ((mCh m bp sp).symm.trans (mCh m bq sq')).source := by
    simpa only [ep, eq, hbp, hbq] using hmem
  rcases ex_tM m bp bq sp sq' hmem' with ⟨g0, hsph, hev⟩
  have hD : (v : Model 6) = fderiv ℝ (trM m g0 (sp != sq')) (ep q) w' := by
    rw [← hinv_v]
    have hmd : MDifferentiableAt I6 I6 ep.symm (ep q) :=
      ((contMDiffOn_chart_symm (I := I6) (n := ↑(⊤ : ℕ∞)) (x := p)).contMDiffAt
        (ep.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
    have hmf : (mfderiv I6 I6
        ep.symm (ep q) w' : Model 6) = fderiv ℝ (ep.symm.trans eq) (ep q) w' := by
      simp only [mfderiv, hmd, ↓reduceIte, writtenInExtChartAt, extChartAt,
        OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, Function.id_comp,
        Set.range_id, fderivWithin_univ]
      rw [ep.left_inv hq]; rfl
    rw [hmf]
    have hev' : (ep.symm.trans eq : Model 6 → Model 6) =ᶠ[nhds (ep q)]
        trM m g0 (sp != sq') := by
      filter_upwards [hev] with z' hz'; simpa only [ep, eq, hbp, hbq] using hz'
    rw [hev'.fderiv_eq]
  have hzq : eq q = trM m g0 (sp != sq') (ep q) := by
    have hself := hev.self_of_nhds
    simpa only [← hbp, ← hbq, ep, eq, OpenPartialHomeomorph.trans_apply,
      (chartAt (Model 6) p).left_inv hq] using hself
  unfold rNm; congr 1
  have hin : (mkD m w hw_smooth hw_per hw_pos).inner q v v =
      bDg m w (eq q) (v : Model 6) (v : Model 6) := by
    simp only [mkD]; rfl
  rw [hin, hD, hzq, diagBilin_apply,
    fd_tM m hw_zper g0 (sp != sq') (fun hb => hsph (bne_iff_ne.mp hb)),
    mul_sum]
  refine sum_congr rfl fun i _ => by ring
private lemma rHs_pos (m : ℕ) : 0 < rHs (gBs m) Set.univ := by
  have hhaar := model6_hausdorff_isAddHaar
  let p₀ : Mf m := (sMk m (0, 0, 0), ((sSt true).symm 0)); let e := chartAt (Model 6) p₀
  let x₀ := e p₀
  have htgt : e.target ∈ nhds x₀ := e.open_target.mem_nhds (e.map_source (mem_chart_source _ p₀))
  rcases Metric.mem_nhds_iff.mp htgt with ⟨rt, hrt, hrt_sub⟩; let ρ : ℝ := rt / 4
  have hρ : 0 < ρ := by positivity
  have hcb_sub : closedBall x₀ (2 * ρ) ⊆ e.target :=
    (Metric.closedBall_subset_ball (show 2 * ρ < rt by dsimp [ρ]; linarith)).trans hrt_sub
  have hbd_cont : ∀ i : Fin 6, Continuous (fun y : Model 6 => dBs m y i) := fun i => by
    have hc : ∀ j : Fin 6, Continuous (fun y : Model 6 => y j) := fun j => (epr j).continuous
    fin_cases i <;> unfold dBs
    · exact continuous_const
    · exact continuous_exp.comp (continuous_const.mul (hc 0))
    · exact continuous_exp.comp (continuous_const.mul (hc 0))
    · exact continuous_const.div
        ((continuous_const.add ((((hc 3).pow 2).add ((hc 4).pow 2)).add ((hc 5).pow 2))).pow 2)
        fun _ => pow_ne_zero 2 (q3_p _).ne'
    · exact continuous_const.div
        ((continuous_const.add ((((hc 3).pow 2).add ((hc 4).pow 2)).add ((hc 5).pow 2))).pow 2)
        fun _ => pow_ne_zero 2 (q3_p _).ne'
    · exact continuous_const.div
        ((continuous_const.add ((((hc 3).pow 2).add ((hc 4).pow 2)).add ((hc 5).pow 2))).pow 2)
        fun _ => pow_ne_zero 2 (q3_p _).ne'
  have hmin_exists : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ closedBall x₀ (2 * ρ),
      ∀ i : Fin 6, δ ^ 2 ≤ dBs m y i := by
    let fmin : Model 6 → ℝ := fun y =>
      (Finset.univ : Finset (Fin 6)).inf' Finset.univ_nonempty fun i => dBs m y i
    have hf_cont : Continuous fmin := by
      have hind : ∀ (s : Finset (Fin 6)) (hs : s.Nonempty),
          Continuous (fun y : Model 6 => s.inf' hs fun i => dBs m y i) := by
        intro s hs
        induction s using Finset.cons_induction with
        | empty => exact absurd hs Finset.not_nonempty_empty
        | cons a s _ ih =>
          rcases s.eq_empty_or_nonempty with rfl | hne
          · simpa using hbd_cont a
          · simpa only [Finset.inf'_cons hne] using (hbd_cont a).min (ih hne)
      exact hind Finset.univ Finset.univ_nonempty
    have hne : (closedBall x₀ (2 * ρ)).Nonempty := ⟨x₀, Metric.mem_closedBall_self (by linarith)⟩
    rcases (isCompact_closedBall x₀ (2 * ρ)).exists_isMinOn hne hf_cont.continuousOn with
      ⟨ym, hym, hmin⟩
    have hym_pos : 0 < fmin ym := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr
      fun i _ => dBp m ym i
    refine ⟨sqrt (fmin ym), sqrt_pos.mpr hym_pos, fun y hy i => ?_⟩
    rw [sq_sqrt hym_pos.le]; exact (hmin hy).trans (Finset.inf'_le _ (mem_univ i))
  rcases hmin_exists with ⟨δ, hδ, hδ_le⟩; let W : Set (Mf m) := e.source ∩ e ⁻¹' ball x₀ (2 * ρ)
  have hW_open : IsOpen W := e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
  have hnorm_lb : ∀ q ∈ W, ∀ v : TangentSpace I6 q, δ * (@norm (Model 6) _ (mfderiv I6 I6 e q v)) ≤
        rNm (gBs m) q v := by
    intro q hq v; let w' : Model 6 := mfderiv I6 I6 e q v
    have h1 := rNm_ch m (fun _ => 1) contDiff_const (fun _ => rfl)
      (fun _ => one_pos) p₀ q hq.1 v
    change _ ≤ rNm (mkD m (fun _ => 1) _ _ _) q v
    rw [h1, one_mul, ← sqrt_sq (mul_nonneg hδ.le (norm_nonneg w'))]; refine sqrt_le_sqrt ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, mul_sum]; refine sum_le_sum fun i _ => ?_
    rw [norm_eq_abs, sq_abs, mul_comm (δ ^ 2)]
    exact mul_le_mul_of_nonneg_left (hδ_le (e q) (ball_subset_closedBall hq.2) i) (sq_nonneg _)
  have hcoord_lip : ∀ (u : Model 6), ‖u‖ = 1 → (∀ q ∈ W, ContMDiffAt I6 I1 1
        (fun r => inner ℝ (e r - x₀) u) q) ∧
      (∀ q ∈ W, ∀ v : TangentSpace I6 q,
        δ * (@abs ℝ _ _ (mfderiv I6 I1 (fun r => inner ℝ (e r - x₀) u) q v)) ≤ rNm (gBs m) q v) :=
          by
    intro u hu; let Lu : Model 6 →L[ℝ] ℝ := innerSL ℝ u
    have hfn : (fun r : Mf m => inner ℝ (e r - x₀) u) = fun r => Lu (e r) - Lu x₀ := by
      ext r; rw [real_inner_comm, ← innerSL_apply_apply ℝ u, map_sub]
    rw [hfn]; refine ⟨fun q hq => ?_, fun q hq v => ?_⟩
    · have hsm : ContDiff ℝ 1 (fun y : Model 6 => Lu y - Lu x₀) :=
        Lu.contDiff.sub contDiff_const
      exact hsm.contMDiff.contMDiffAt.comp q (((contMDiffOn_chart (I := I6)
          (n := ↑(⊤ : ℕ∞)) (x := p₀)).contMDiffAt
          (e.open_source.mem_nhds hq.1)).of_le (WithTop.coe_le_coe.mpr le_top))
    · have hde : MDifferentiableAt I6
          I6 e q :=
        ((contMDiffOn_chart (I := I6) (n := ↑(⊤ : ℕ∞)) (x := p₀)).contMDiffAt
          (e.open_source.mem_nhds hq.1)).mdifferentiableAt (by simp)
      have hsub_f : HasFDerivAt (fun y : Model 6 => Lu y - Lu x₀) Lu (e q) :=
        Lu.hasFDerivAt.sub_const (Lu x₀)
      have hcomp := mfderiv_comp q (hsub_f.differentiableAt.mdifferentiableAt) hde
      have hfeq : mfderiv I6 I1
          (fun y : Model 6 => Lu y - Lu x₀) (e q) = Lu := by
        rw [mfderiv_eq_fderiv, hsub_f.fderiv]
      change δ * (@abs ℝ _ _ (mfderiv _ _ ((fun y => Lu y - Lu x₀) ∘ e) q v)) ≤ _; rw [hcomp, hfeq]
      change δ * |Lu (mfderiv I6 I6 e q v)| ≤ _; set mv : Model 6 := mfderiv I6 I6 e q v
      have hcs : |Lu mv| ≤ ‖mv‖ := by
        simpa only [Lu, innerSL_apply_apply, hu, one_mul] using abs_real_inner_le_norm u mv
      exact (mul_le_mul_of_nonneg_left hcs hδ.le).trans (hnorm_lb q hq v)
  have hnorm_diff : ∀ {γ : ℝ → Mf m},
      ContMDiff I1 I6 1 γ →
      ∀ {τ : ℝ}, 0 ≤ τ → τ ≤ 1 → (∀ s ∈ Set.Icc 0 τ, γ s ∈ W) →
      rPL (gBs m) γ 0 1 ≠ ⊤ →
      δ * ‖e (γ τ) - e (γ 0)‖ ≤ (rPL (gBs m) γ 0 1).toReal := by
    intro γ hγ τ hτ0 hτ1 hstay htop
    by_cases hzero : e (γ τ) - e (γ 0) = 0
    · rw [hzero, norm_zero, mul_zero]; exact ENNReal.toReal_nonneg
    · let u : Model 6 := ‖e (γ τ) - e (γ 0)‖⁻¹ • (e (γ τ) - e (γ 0))
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hzero)]
      rcases hcoord_lip u hu with ⟨hd, hl⟩
      have hb := path_le (gBs m) hδ hd hl hγ hτ0 hτ1 hstay htop
      have hval : inner ℝ (e (γ τ) - x₀) u - inner ℝ (e (γ 0) - x₀) u = ‖e (γ τ) - e (γ 0)‖ := by
        rw [← inner_sub_left, show (e (γ τ) - x₀) - (e (γ 0) - x₀) = e (γ τ) - e (γ 0) by abel1]
        simp only [u, inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hzero), one_mul]
      rwa [hval, abs_of_nonneg (norm_nonneg _)] at hb
  let U : Set (Mf m) := e.symm '' ball x₀ ρ; let K : NNReal := ⟨2 / δ, by positivity⟩
  have hlip_e : @LipschitzOnWith (Mf m) (Model 6) (rEM (gBs m)).1.toPseudoEMetricSpace
      _ K e U := by
    intro p hp q hq; rcases hp with ⟨yp, hyp, rfl⟩; rcases hq with ⟨yq, hyq, rfl⟩
    have hyp_t : yp ∈ e.target := hcb_sub (ball_subset_closedBall
      (ball_subset_ball (by linarith) hyp))
    have hyq_t : yq ∈ e.target := hcb_sub (ball_subset_closedBall
      (ball_subset_ball (by linarith) hyq))
    rw [e.right_inv hyp_t, e.right_inv hyq_t, riemEMetric_edist]
    by_cases hlt : riemDist (gBs m) (e.symm yp) (e.symm yq) < ofR (δ * ρ)
    · have hle_all : ∀ r : ENNReal,
          riemDist (gBs m) (e.symm yp) (e.symm yq) < r →
          r < ofR (δ * ρ) →
          edist yp yq ≤ (K : ENNReal) * r := by
        intro r hr1 hr2; rcases exists_path_of_riemDist_lt (gBs m) hr1 with ⟨γ, h0, h1, hγ, hlen⟩
        have hlen_lt : rPL (gBs m) γ 0 1 < ofR (δ * ρ) := hlen.trans hr2
        have htop : rPL (gBs m) γ 0 1 ≠ ⊤ := hlen_lt.ne_top
        let η' : ℝ := (rPL (gBs m) γ 0 1).toReal / δ
        have hη'_lt : η' < ρ := by
          rw [div_lt_iff₀ hδ, mul_comm]
          exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hδ hρ)).mp
            (by rwa [ENNReal.ofReal_toReal htop])
        let Kc : Set (Mf m) := e.symm '' closedBall x₀ (ρ + η')
        have hcb' : closedBall x₀ (ρ + η') ⊆ ball x₀ (2 * ρ) :=
          Metric.closedBall_subset_ball (by linarith)
        have hKc_closed : IsClosed Kc := ((isCompact_closedBall x₀ (ρ + η')).image_of_continuousOn
            (e.symm.continuousOn.mono (hcb'.trans (ball_subset_closedBall.trans hcb_sub)))).isClosed
        have hKc_W : Kc ⊆ W := by
          rintro _ ⟨z, hz, rfl⟩
          have hzt : z ∈ e.target := hcb_sub (ball_subset_closedBall (hcb' hz))
          exact ⟨e.map_target hzt, by
            simp only [Set.mem_preimage, e.right_inv hzt]; exact hcb' hz⟩
        have h0W : γ 0 ∈ W := by
          rw [h0]; exact ⟨e.map_target hyp_t, by
            simp only [Set.mem_preimage, e.right_inv hyp_t]
            exact ball_subset_ball (by linarith) hyp⟩
        have hstay : ∀ τ ∈ Set.Icc (0 : ℝ) 1, γ τ ∈ W :=
          path_stays_of_closed_trap hW_open hKc_closed hKc_W hγ.continuous h0W fun τ hτ hs => by
            have hb := hnorm_diff hγ hτ.1 hτ.2 hs htop
            have hdle : ‖e (γ τ) - e (γ 0)‖ ≤ η' := by rw [le_div_iff₀ hδ, mul_comm]; exact hb
            have h0e : e (γ 0) = yp := by rw [h0, e.right_inv hyp_t]
            refine ⟨e (γ τ), ?_, e.left_inv (hs τ ⟨hτ.1, le_rfl⟩).1⟩
            rw [Metric.mem_closedBall, dist_eq_norm]
            calc ‖e (γ τ) - x₀‖ = ‖(e (γ τ) - yp) + (yp - x₀)‖ := by congr 1; abel1
              _ ≤ ‖e (γ τ) - yp‖ + ‖yp - x₀‖ := norm_add_le _ _
              _ ≤ η' + ρ := add_le_add (h0e ▸ hdle) (mem_ball.mp hyp).le
              _ = ρ + η' := add_comm _ _
        have hfinal := hnorm_diff hγ zero_le_one le_rfl hstay htop
        rw [h0, h1, e.right_inv hyp_t, e.right_inv hyq_t] at hfinal
        have hdist : dist yp yq ≤ (2 / δ) * r.toReal := by
          rw [dist_comm, dist_eq_norm]
          have h1' : ‖yq - yp‖ ≤ (1 / δ) * (rPL (gBs m) γ 0 1).toReal := by
            rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ, mul_comm]; exact hfinal
          have h2' : (rPL (gBs m) γ 0 1).toReal ≤ r.toReal :=
            ENNReal.toReal_mono hr2.ne_top hlen.le
          have hnn : 0 ≤ r.toReal := ENNReal.toReal_nonneg
          calc ‖yq - yp‖ ≤ (1 / δ) * r.toReal :=
                h1'.trans (mul_le_mul_of_nonneg_left h2' (by positivity))
            _ ≤ (2 / δ) * r.toReal :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hδ.le) hnn
        rw [edist_dist, show (K : ENNReal) = ofR (2 / δ) from
          (ENNReal.ofReal_coe_nnreal).symm, ← ENNReal.ofReal_toReal hr2.ne_top,
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hdist
      refine le_of_forall_gt_imp_ge_of_dense fun z hz => ?_
      have hK0 : (0 : ENNReal) < (K : ENNReal) :=
        ENNReal.coe_pos.mpr (Subtype.mk_lt_mk.mpr (by positivity))
      have hlt_div : riemDist (gBs m) (e.symm yp) (e.symm yq) < z / (K : ENNReal) :=
        (ENNReal.lt_div_iff_mul_lt (Or.inl hK0.ne') (Or.inl ENNReal.coe_ne_top)).mpr
          (by rwa [mul_comm])
      rcases exists_between (lt_min hlt hlt_div) with ⟨r, hr1, hr2⟩
      calc edist yp yq ≤ (K : ENNReal) * r :=
            hle_all r hr1 (hr2.trans_le (min_le_left _ _))
        _ ≤ (K : ENNReal) * (z / (K : ENNReal)) :=
            mul_le_mul_of_nonneg_left (hr2.le.trans (min_le_right _ _)) bot_le
        _ = z := ENNReal.mul_div_cancel hK0.ne' ENNReal.coe_ne_top
    · have hge : ofR (δ * ρ) ≤ riemDist (gBs m) (e.symm yp) (e.symm yq) :=
        le_of_not_gt hlt
      have hd_le : dist yp yq ≤ 2 * ρ :=
        calc dist yp yq ≤ dist yp x₀ + dist x₀ yq := dist_triangle yp x₀ yq
          _ ≤ ρ + ρ := add_le_add (mem_ball.mp hyp).le
              (by rw [dist_comm]; exact (mem_ball.mp hyq).le)
          _ = 2 * ρ := by ring
      calc edist yp yq = ofR (dist yp yq) := edist_dist yp yq
        _ ≤ ofR (2 * ρ) := ENNReal.ofReal_le_ofReal hd_le
        _ = (K : ENNReal) * ofR (δ * ρ) := by
            rw [show (K : ENNReal) = ofR (2 / δ) from
              (ENNReal.ofReal_coe_nnreal).symm, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp
        _ ≤ (K : ENNReal) * riemDist (gBs m) (e.symm yp) (e.symm yq) :=
            mul_le_mul_of_nonneg_left hge bot_le
  have himg : model6Haus (e '' U) ≤ (K : ENNReal) ^ (6 : ℝ) * rHs (gBs m) U :=
    @LipschitzOnWith.hausdorffMeasure_image_le (Mf m) (Model 6) (rEM (gBs m)).1 _ (borel (Mf m))
      (@BorelSpace.mk _ (rEM (gBs m)).1.toUniformSpace.toTopologicalSpace
        (borel (Mf m)) ((rEM (gBs m)).2.1.symm ▸ rfl)) _ _
      _ _ _ hlip_e (6 : ℝ) (by norm_num)
  have heU : e '' U = ball x₀ ρ := by
    ext y; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rwa [e.right_inv (hcb_sub (ball_subset_closedBall (ball_subset_ball (by linarith) hz)))]
    · intro hy
      refine ⟨e.symm y, ⟨y, hy, rfl⟩, e.right_inv
        (hcb_sub (ball_subset_closedBall (ball_subset_ball (by linarith) hy)))⟩
  rw [heU] at himg
  have hball_pos : 0 < model6Haus (ball x₀ ρ) :=
    @IsOpen.measure_pos _ _ _ _ hhaar.toIsOpenPosMeasure _ isOpen_ball ⟨x₀, mem_ball_self hρ⟩
  have hU_pos : 0 < rHs (gBs m) U := by
    by_contra h0
    have hz : rHs (gBs m) U = 0 := le_antisymm (le_of_not_gt h0) bot_le; rw [hz, mul_zero] at himg
    exact not_le_of_gt hball_pos himg
  exact hU_pos.trans_le (MeasureTheory.measure_mono (Set.subset_univ U))
private def slb (m : ℕ) (a b : ℝ) : Set (Mf m) :=
  { p | p.1 ∈ sMk m '' { x : ℝ × ℝ × ℝ | a < x.1 ∧ x.1 < b } }
private lemma op_slb (m : ℕ) (a b : ℝ) : IsOpen (slb m a b) := ((oqm_s m).isOpenMap _
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const))).preimage continuous_fst
private lemma measurableSet_slab (m : ℕ) (a b : ℝ) : MeasurableSet (slb m a b) :=
  (op_slb m a b).measurableSet
private lemma disjoint_slab (m : ℕ) {a₁ b₁ a₂ b₂ : ℝ} (ha : 0 ≤ a₁)
    (h12 : b₁ ≤ a₂) (hb : b₂ ≤ 1) :
    Disjoint (slb m a₁ b₁) (slb m a₂ b₂) := by
  refine Set.disjoint_left.mpr ?_
  rintro p ⟨x₁, hx₁, heq₁⟩ ⟨x₂, hx₂, heq₂⟩
  rcases Quotient.exact (s := sRl m) (heq₁.trans heq₂.symm) with ⟨⟨k, _, _⟩, hact⟩
  have hk : x₂.1 = x₁.1 + (k : ℝ) := (congrArg Prod.fst hact).symm
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2]
  have hk_lt : (k : ℝ) < 1 := by linarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2]
  have hk0 : k = 0 := by
    have h1' : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have h2' : k < 1 := by exact_mod_cast hk_lt
    omega
  rw [hk0, Int.cast_zero, add_zero] at hk; linarith [hx₁.2, hx₂.1]
private lemma slab_theta_unique (m : ℕ) {a b : ℝ} (hlen : b - a ≤ 1) {x y : ℝ × ℝ × ℝ}
    (hx : a < x.1 ∧ x.1 < b) (hy : a < y.1 ∧ y.1 < b) (heq : sMk m x = sMk m y) :
    x.1 = y.1 ∧ ∃ p1 q1 : ℤ, y = solAct m (0, p1, q1) x := by
  rcases Quotient.exact (s := sRl m) heq with ⟨⟨k, p1, q1⟩, hact⟩
  have hk : y.1 = x.1 + (k : ℝ) := (congrArg Prod.fst hact).symm
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith)
    have h2 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
    omega
  subst hk0; exact ⟨by simpa using hk.symm, p1, q1, hact.symm⟩
private noncomputable def sTh (m : ℕ) (a b : ℝ) (p : Mf m) : ℝ :=
  @dite _ (p ∈ slb m a b) (Classical.propDecidable _) (fun h => (Classical.choose h).1) (fun _ =>
    a)
private lemma slabTheta_eq (m : ℕ) {a b : ℝ} (hlen : b - a ≤ 1) {p : Mf m} {x : ℝ × ℝ × ℝ}
    (hx : a < x.1 ∧ x.1 < b) (hp : sMk m x = p.1) :
    sTh m a b p = x.1 := by
  have hmem : p ∈ slb m a b := ⟨x, hx, hp⟩; simp only [sTh, dif_pos hmem]
  have hspec := Classical.choose_spec hmem
  exact (slab_theta_unique m hlen hspec.1 hx (hspec.2.trans hp.symm)).1
private lemma sTh_lip (m : ℕ) {a b : ℝ} (hlen : b - a ≤ 1)
    (w : ℝ → ℝ) (hw_smooth : ContDiff ℝ ↑(⊤ : ℕ∞) w)
    (hw_per : ∀ θ, w (θ + 1) = w θ) (hw_pos : ∀ θ, 0 < w θ) {c : ℝ} (hc : 0 < c)
    (hw_lb : ∀ θ ∈ Set.Ioo a b, c ^ 2 ≤ w θ) :
    let gw := mkD m w hw_smooth hw_per hw_pos
    (∀ q ∈ slb m a b, ContMDiffAt I6 I1 1 (sTh m a b) q) ∧
    (∀ q ∈ slb m a b, ∀ v : TangentSpace I6 q,
      c * (@abs ℝ _ _ (mfderiv I6 I1 (sTh m a b) q v)) ≤ rNm gw q v) := by
  intro gw
  have hw_zper : ∀ (θ : ℝ) (k : ℤ), w (θ + (k : ℝ)) = w θ := fun θ k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      push_cast; rw [show θ + ((n : ℝ) + 1) = (θ + (n : ℝ)) + 1 by ring, hw_per]; simpa using ih
    | pred n ih =>
      push_cast; rw [← hw_per (θ + (-(n : ℝ) - 1)),
        show θ + (-(n : ℝ) - 1) + 1 = θ + (-(n : ℝ)) by ring]; simpa using ih
  have hloc : ∀ q ∈ slb m a b, ∃ k : ℤ,
      sTh m a b =ᶠ[nhds q] fun r => chartAt (Model 6) q r 0 + (k : ℝ) := by
    intro q ⟨x, hx, hxq⟩; let eq := chartAt (Model 6) q
    rcases chart_mem_atlas (Model 6) q with ⟨bq, sq', hbq⟩
    have hq_sol : sMk m (uSl (eq q)) = q.1 := by
      have h := congrArg Prod.fst (eq.left_inv (mem_chart_source _ q))
      simpa only [eq, hbq, mCs] using h
    rcases Quotient.exact (s := sRl m) (hq_sol.trans hxq.symm) with ⟨⟨k, _, _⟩, hact⟩
    have hk : x.1 = eq q 0 + (k : ℝ) := by
      have h1 := congrArg Prod.fst hact; simpa only [solAct, uSl] using h1.symm
    let δ : ℝ := min (x.1 - a) (b - x.1)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
    have hopen_u : eq.source ∩ eq ⁻¹' ball (eq q) δ ∈ nhds q :=
      (eq.continuousOn.isOpen_inter_preimage eq.open_source isOpen_ball).mem_nhds
        ⟨mem_chart_source _ q, mem_ball_self hδ⟩
    refine ⟨k, ?_⟩
    filter_upwards [hopen_u] with r ⟨hr_src, hr_ball⟩
    have hdiff : |eq r 0 - eq q 0| < δ := by
      have h1 : |eq r 0 - eq q 0| ≤ ‖eq r - eq q‖ := by
        simpa only [PiLp.sub_apply, norm_eq_abs] using (PiLp.norm_apply_le (eq r - eq q) 0)
      have hrb : dist (eq r) (eq q) < δ := hr_ball; rw [dist_eq_norm] at hrb; exact h1.trans_lt hrb
    rcases abs_lt.mp hdiff with ⟨hlo, hhi⟩
    have hr_sol : sMk m (uSl (eq r)) = r.1 := by
      have h := congrArg Prod.fst (eq.left_inv hr_src); simpa only [eq, hbq, mCs] using h
    let xr := solAct m (k, 0, 0) (uSl (eq r))
    have hxr_sol : sMk m xr = r.1 :=
      (Quotient.sound (s := sRl m) ⟨(k, 0, 0), rfl⟩).symm.trans hr_sol
    have hxr1 : xr.1 = eq r 0 + (k : ℝ) := rfl
    have hxr_in : a < xr.1 ∧ xr.1 < b :=
      ⟨by linarith [min_le_left (x.1 - a) (b - x.1)],
       by linarith [min_le_right (x.1 - a) (b - x.1)]⟩
    exact slabTheta_eq m hlen hxr_in hxr_sol
  refine ⟨fun q hq => ?_, fun q hq v => ?_⟩
  · rcases hloc q hq with ⟨k, hev⟩
    have hsm : ContDiff ℝ 1 (fun y : Model 6 =>
        (epr 0) y + (k : ℝ)) :=
      (epr 0).contDiff.add contDiff_const
    have hcmd : ContMDiffAt I6 I1 1 (fun r => (epr 0) (chartAt (Model 6) q r) + (k : ℝ)) q :=
      hsm.contMDiff.contMDiffAt.comp q (((contMDiffOn_chart (I := I6)
          (n := ↑(⊤ : ℕ∞)) (x := q)).contMDiffAt
          (chart_source_mem_nhds _ q)).of_le (WithTop.coe_le_coe.mpr le_top))
    exact hcmd.congr_of_eventuallyEq hev
  · rcases hloc q hq with ⟨k, hev⟩; let L0 : Model 6 →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hth : sTh m a b q = chartAt (Model 6) q q 0 + (k : ℝ) := hev.self_of_nhds
    have hth_in : sTh m a b q ∈ Set.Ioo a b := by
      rcases hq with ⟨x, hx, hxq⟩; rw [slabTheta_eq m hlen hx hxq]; exact hx
    have hw_eq : w (chartAt (Model 6) q q 0) = w (sTh m a b q) := by
      rw [hth]; exact (hw_zper _ k).symm
    have hsub : HasFDerivAt (fun y : Model 6 => L0 y + (k : ℝ)) L0 (chartAt (Model 6) q q) :=
      L0.hasFDerivAt.add_const (k : ℝ)
    have hde : MDifferentiableAt I6 I6 (chartAt (Model 6) q) q :=
      ((contMDiffOn_chart (I := I6) (n := ↑(⊤ : ℕ∞)) (x := q)).contMDiffAt
        (chart_source_mem_nhds _ q)).mdifferentiableAt (by simp)
    let w' : Model 6 := mfderiv I6 I6 (chartAt (Model 6) q) q v
    have hmf : (show ℝ from mfderiv I6 I1
        (sTh m a b) q v) = w' 0 := by
      rw [hev.mfderiv_eq]
      change mfderiv _ _ ((fun y => L0 y + (k : ℝ)) ∘ chartAt (Model 6) q) q v = _
      rw [mfderiv_comp q (hsub.differentiableAt.mdifferentiableAt) hde,
        mfderiv_eq_fderiv (f := fun y => L0 y + (k : ℝ)), hsub.fderiv]
      rfl
    have hmf' : (@abs ℝ _ _ (mfderiv I6 I1 (sTh m a b) q v)) = |w' 0| := congrArg (@abs ℝ _ _) hmf
    refine (le_of_eq (congrArg (c * ·) hmf')).trans ?_
    rw [rNm_ch m w hw_smooth hw_per hw_pos q q (mem_chart_source _ q) v, hw_eq]
    change c * |w' 0| ≤ sqrt (w (sTh m a b q) * ∑ i : Fin 6, w' i ^ 2 *
      dBs m (chartAt (Model 6) q q) i)
    rw [← sqrt_sq (mul_nonneg hc.le (abs_nonneg (w' 0)))]; refine sqrt_le_sqrt ?_
    rw [mul_pow, sq_abs]
    have h0_le : w' 0 ^ 2 ≤ ∑ i : Fin 6, w' i ^ 2 * dBs m (chartAt (Model 6) q q) i := by
      have hterm : w' 0 ^ 2 = w' 0 ^ 2 * dBs m (chartAt (Model 6) q q) 0 := by simp [dBs]
      rw [hterm]
      exact Finset.single_le_sum (fun i _ => mul_nonneg (sq_nonneg _) (dBp m _ i).le) (mem_univ 0)
    exact (mul_le_mul_of_nonneg_right (hw_lb _ hth_in) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left h0_le (hw_pos _).le)
private lemma isClosed_closedSlab (m : ℕ) (a b : ℝ) :
    IsClosed { p : Mf m | p.1 ∈ sMk m '' { x : ℝ × ℝ × ℝ | a ≤ x.1 ∧ x.1 ≤ b } } := by
  by_cases hab : a ≤ b
  · let K : Set (ℝ × ℝ × ℝ) := Set.Icc a b ×ˢ (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
    let f : ℝ × ℝ × ℝ → SM m := fun z =>
      sMk m (z.1, (lLn m z.2.1 z.2.2).1, (lLn m z.2.1 z.2.2).2)
    have hf : Continuous f := (oqm_s m).continuous.comp (by unfold lLn; fun_prop)
    have himg : sMk m '' { x : ℝ × ℝ × ℝ | a ≤ x.1 ∧ x.1 ≤ b } = f '' K := by
      ext q; constructor
      · rintro ⟨x, hx, rfl⟩; let uv := lIv m (x.2.1, x.2.2); let p1 : ℤ := -Int.floor uv.1
        let q1 : ℤ := -Int.floor uv.2
        refine ⟨(x.1, uv.1 + (p1 : ℝ), uv.2 + (q1 : ℝ)),
          ⟨hx, ⟨by simp [p1]; linarith [Int.floor_le uv.1],
                by simp [p1]; linarith [Int.lt_floor_add_one uv.1]⟩,
               ⟨by simp [q1]; linarith [Int.floor_le uv.2],
                by simp [q1]; linarith [Int.lt_floor_add_one uv.2]⟩⟩, ?_⟩
        have hl := latLin_add m uv.1 uv.2 (p1 : ℝ) (q1 : ℝ)
        have hli : lLn m uv.1 uv.2 = (x.2.1, x.2.2) := latLin_latInv m (x.2.1, x.2.2)
        have h1 : (lLn m (uv.1 + (p1 : ℝ)) (uv.2 + (q1 : ℝ))).1 =
            x.2.1 + (lVc m p1 q1).1 := by rw [hl, hli]; rfl
        have h2 : (lLn m (uv.1 + (p1 : ℝ)) (uv.2 + (q1 : ℝ))).2 =
            x.2.2 + (lVc m p1 q1).2 := by rw [hl, hli]; rfl
        change sMk m (x.1, (lLn m (uv.1 + (p1 : ℝ)) (uv.2 + (q1 : ℝ))).1,
          (lLn m (uv.1 + (p1 : ℝ)) (uv.2 + (q1 : ℝ))).2) = sMk m x
        rw [h1, h2]
        exact (Quotient.sound (s := sRl m) ⟨(0, p1, q1), by
          simp [solAct]⟩).symm
      · rintro ⟨z, hz, rfl⟩; exact ⟨(z.1, (lLn m z.2.1 z.2.2).1, (lLn m z.2.1 z.2.2).2), hz.1, rfl⟩
    have hcomp : IsCompact (sMk m '' { x : ℝ × ℝ × ℝ | a ≤ x.1 ∧ x.1 ≤ b }) := by
      rw [himg]; exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image hf
    exact hcomp.isClosed.preimage continuous_fst
  · have hemp : { p : Mf m | p.1 ∈ sMk m '' { x : ℝ × ℝ × ℝ | a ≤ x.1 ∧ x.1 ≤ b } } = ∅ := by
      ext p; constructor
      · rintro ⟨x, ⟨h1, h2⟩, _⟩; exact False.elim (hab (h1.trans h2))
      · exact False.elim
    rw [hemp]; exact isClosed_empty
private lemma path_stays_in_slab (m : ℕ) {a b a' b' : ℝ} (haa' : a < a') (_ : a' < b')
    (hbb' : b' < b) (hlen_ab : b - a ≤ 1)
    (w : ℝ → ℝ) (hw_smooth : ContDiff ℝ ↑(⊤ : ℕ∞) w)
    (hw_per : ∀ θ, w (θ + 1) = w θ) (hw_pos : ∀ θ, 0 < w θ) {c : ℝ} (hc : 0 < c)
    (hw_lb : ∀ θ ∈ Set.Ioo a b, c ^ 2 ≤ w θ)
    {γ : ℝ → Mf m}
    (hγ : ContMDiff I1 I6 1 γ)
    (h0 : γ 0 ∈ slb m a' b')
    (hplen : rPL (mkD m w hw_smooth hw_per hw_pos) γ 0 1 <
      ofR (c * min (a' - a) (b - b'))) :
    ∀ τ ∈ Set.Icc (0 : ℝ) 1, γ τ ∈ slb m a b := by
  let gw := mkD m w hw_smooth hw_per hw_pos; let η : ℝ := min (a' - a) (b - b')
  have hη : 0 < η := lt_min (sub_pos.mpr haa') (sub_pos.mpr hbb')
  have htop : rPL gw γ 0 1 ≠ ⊤ := hplen.ne_top
  let η' : ℝ := (rPL gw γ 0 1).toReal / c
  have hη'_lt : η' < η := by
    rw [div_lt_iff₀ hc, mul_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hc hη)).mp (by rwa [ENNReal.ofReal_toReal htop])
  rcases sTh_lip m hlen_ab w hw_smooth hw_per hw_pos hc hw_lb with ⟨hd, hl⟩
  let K : Set (Mf m) :=
    { q | q.1 ∈ sMk m '' { x : ℝ × ℝ × ℝ | a' - η' ≤ x.1 ∧ x.1 ≤ b' + η' } }
  have hKW : K ⊆ slb m a b := by
    rintro q ⟨x, ⟨hx1, hx2⟩, hxq⟩
    exact ⟨x, ⟨by linarith [min_le_left (a' - a) (b - b')],
               by linarith [min_le_right (a' - a) (b - b')]⟩, hxq⟩
  have h0_th : a' < sTh m a b (γ 0) ∧ sTh m a b (γ 0) < b' := by
    rcases h0 with ⟨x, hx, hxq⟩
    rw [slabTheta_eq m hlen_ab ⟨haa'.trans hx.1, hx.2.trans hbb'⟩ hxq]; exact hx
  have h0W : γ 0 ∈ slb m a b := by
    rcases h0 with ⟨x, hx, hxq⟩; exact ⟨x, ⟨haa'.trans hx.1, hx.2.trans hbb'⟩, hxq⟩
  refine path_stays_of_closed_trap (op_slb m a b) (isClosed_closedSlab m _ _) hKW
    hγ.continuous h0W fun τ hτ hs => ?_
  have hb := path_le gw hc hd hl hγ hτ.1 hτ.2 hs htop
  have hdle : |sTh m a b (γ τ) - sTh m a b (γ 0)| ≤ η' := by rw [le_div_iff₀ hc, mul_comm]; exact hb
  rcases hs τ ⟨hτ.1, le_rfl⟩ with ⟨x, hx, hxq⟩; rw [slabTheta_eq m hlen_ab hx hxq] at hdle
  rcases abs_le.mp hdle with ⟨hlo, hhi⟩
  exact ⟨x, ⟨by linarith [hlo, h0_th.1], by linarith [hhi, h0_th.2]⟩, hxq⟩
private lemma rHs_bds (m : ℕ) {a b : ℝ} (hab : a < b)
    (hlen_ab : b - a ≤ 1) (w : ℝ → ℝ) (hw_smooth : ContDiff ℝ ↑(⊤ : ℕ∞) w)
    (hw_per : ∀ θ, w (θ + 1) = w θ) (hw_pos : ∀ θ, 0 < w θ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hlo : ∀ θ ∈ Set.Ioo a b, c₁ ≤ w θ) (hhi : ∀ θ ∈ Set.Ioo a b, w θ ≤ c₂) :
    let gw := mkD m w hw_smooth hw_per hw_pos
    ofR (c₁ ^ 3) * rHs (gBs m) (slb m a b) ≤ rHs gw (slb m a b) ∧
    rHs gw (slb m a b) ≤
      ofR (c₂ ^ 3) * rHs (gBs m) (slb m a b) := by
  intro gw
  have hc₂ : 0 < c₂ :=
    lt_of_lt_of_le hc₁ ((hlo ((a + b) / 2) ⟨by linarith, by linarith⟩).trans
      (hhi ((a + b) / 2) ⟨by linarith, by linarith⟩))
  have hw_zper : ∀ (θ : ℝ) (k : ℤ), w (θ + (k : ℝ)) = w θ := fun θ k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      push_cast; rw [show θ + ((n : ℝ) + 1) = (θ + (n : ℝ)) + 1 by ring, hw_per]; simpa using ih
    | pred n ih =>
      push_cast; rw [← hw_per (θ + (-(n : ℝ) - 1)),
        show θ + (-(n : ℝ) - 1) + 1 = θ + (-(n : ℝ)) by ring]; simpa using ih
  have hnorm_scale : ∀ q ∈ slb m a b, ∀ v : TangentSpace I6 q,
      rNm gw q v = sqrt (w (sTh m a b q)) * rNm (gBs m) q v := by
    intro q ⟨x, hx, hxq⟩ v; have hth : sTh m a b q = x.1 := slabTheta_eq m hlen_ab hx hxq
    rcases chart_mem_atlas (Model 6) q with ⟨bq, sq', hbq⟩
    have hq_sol : sMk m (uSl (chartAt (Model 6) q q)) = q.1 := by
      have h := congrArg Prod.fst ((chartAt (Model 6) q).left_inv (mem_chart_source _ q))
      simpa only [hbq, mCs] using h
    rcases Quotient.exact (s := sRl m) (hq_sol.trans hxq.symm) with ⟨⟨k, _, _⟩, hact⟩
    have hw_eq : w (chartAt (Model 6) q q 0) = w (sTh m a b q) := by
      have h1 : x.1 = chartAt (Model 6) q q 0 + (k : ℝ) := by
        simpa only [solAct, uSl] using (congrArg Prod.fst hact).symm
      rw [hth, h1, hw_zper]
    rw [rNm_ch m w hw_smooth hw_per hw_pos q q (mem_chart_source _ q) v,
      show rNm (gBs m) q v = _ from
        rNm_ch m (fun _ => 1) contDiff_const (fun _ => rfl)
          (fun _ => one_pos) q q (mem_chart_source _ q) v,
      one_mul, hw_eq, sqrt_mul (hw_pos _).le]
  have hinner : ∀ (a' b' : ℝ), a < a' → a' < b' → b' < b →
      ofR (c₁ ^ 3) * rHs (gBs m) (slb m a' b') ≤ rHs gw (slb m a' b') ∧
      rHs gw (slb m a' b') ≤
        ofR (c₂ ^ 3) * rHs (gBs m) (slb m a' b') := by
    intro a' b' haa' hab' hbb'; let η : ℝ := min (a' - a) (b - b')
    have hη : 0 < η := lt_min (sub_pos.mpr haa') (sub_pos.mpr hbb')
    have hsc1_pos : 0 < sqrt c₁ := sqrt_pos.mpr hc₁; have hsc2_pos : 0 < sqrt c₂ := sqrt_pos.mpr hc₂
    have hpow2 : sqrt c₂ ^ 6 = c₂ ^ 3 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_sqrt hc₂.le]
    have hpow1 : (sqrt c₁)⁻¹ ^ 6 = (c₁ ^ 3)⁻¹ := by
      rw [inv_pow, show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_sqrt hc₁.le]
    have hupper : rHs gw (slb m a' b') ≤
        ofR (c₂ ^ 3) * rHs (gBs m) (slb m a' b') := by
      have h := map_rHs (gBs m) gw id (slb m a' b')
        (η := ofR (η / 2)) (ENNReal.ofReal_pos.mpr (half_pos hη)) hsc2_pos
        (fun p hp q _ hpq => by
          have hlt : riemDist (gBs m) p q < ofR η :=
            hpq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη))
          refine le_of_forall_gt_imp_ge_of_dense fun z hz => ?_
          have hsc2_e : (0 : ENNReal) < ofR (sqrt c₂) := ENNReal.ofReal_pos.mpr hsc2_pos
          have hlt_d : riemDist (gBs m) p q < z / ofR (sqrt c₂) :=
            (ENNReal.lt_div_iff_mul_lt (Or.inl hsc2_e.ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
              (by rwa [mul_comm])
          rcases exists_between (lt_min hlt hlt_d) with ⟨r, hr1, hr2⟩
          rcases exists_path_of_riemDist_lt (gBs m) hr1 with ⟨γ, h0, h1, hγ, hlen⟩
          have hstay : ∀ τ ∈ Set.Icc (0 : ℝ) 1, γ τ ∈ slb m a b :=
            path_stays_in_slab m haa' hab' hbb' hlen_ab (fun _ => 1) contDiff_const
              (fun _ => rfl) (fun _ => one_pos) one_pos (fun _ _ => by norm_num) hγ
              (h0.symm ▸ hp) (by rw [one_mul]; exact hlen.trans (hr2.trans_le (min_le_left _ _)))
          have hplen_le : rPL gw γ 0 1 ≤
              ofR (sqrt c₂) * rPL (gBs m) γ 0 1 := by
            rw [riemPathLen_eq_lintegral, riemPathLen_eq_lintegral,
              ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine MeasureTheory.setLIntegral_mono' measurableSet_Icc fun τ hτ => ?_
            rw [hnorm_scale (γ τ) (hstay τ hτ), ← ENNReal.ofReal_mul hsc2_pos.le]
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
              (sqrt_le_sqrt (hhi _ ?_)) (riemNorm_nonneg _ _ _))
            rcases hstay τ hτ with ⟨x, hx, hxq⟩; rw [slabTheta_eq m hlen_ab hx hxq]; exact hx
          calc riemDist gw p q ≤ rPL gw γ 0 1 :=
                riemDist_le_pathLen gw hγ.contMDiffOn h0 h1 zero_le_one
            _ ≤ ofR (sqrt c₂) * r := hplen_le.trans (mul_le_mul_of_nonneg_left hlen.le bot_le)
            _ ≤ ofR (sqrt c₂) * (z / ofR (sqrt c₂)) :=
                mul_le_mul_of_nonneg_left (hr2.le.trans (min_le_right _ _)) bot_le
            _ = z := ENNReal.mul_div_cancel hsc2_e.ne' ENNReal.ofReal_ne_top)
      simpa only [Set.image_id, hpow2] using h
    have hlower : ofR (c₁ ^ 3) * rHs (gBs m) (slb m a' b') ≤
        rHs gw (slb m a' b') := by
      have h := map_rHs gw (gBs m) id (slb m a' b') (η := ofR (sqrt c₁ * η / 2))
        (ENNReal.ofReal_pos.mpr (half_pos (mul_pos hsc1_pos hη))) (inv_pos.mpr hsc1_pos)
        (fun p hp q _ hpq => by
          have hlt : riemDist gw p q < ofR (sqrt c₁ * η) :=
            hpq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hsc1_pos hη)).mpr
              (half_lt_self (mul_pos hsc1_pos hη)))
          refine le_of_forall_gt_imp_ge_of_dense fun z hz => ?_
          have hsc1_e : (0 : ENNReal) < ofR (sqrt c₁)⁻¹ :=
            ENNReal.ofReal_pos.mpr (inv_pos.mpr hsc1_pos)
          have hlt_d : riemDist gw p q < z / ofR (sqrt c₁)⁻¹ :=
            (ENNReal.lt_div_iff_mul_lt (Or.inl hsc1_e.ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
              (by rwa [mul_comm])
          rcases exists_between (lt_min hlt hlt_d) with ⟨r, hr1, hr2⟩
          rcases exists_path_of_riemDist_lt gw hr1 with ⟨γ, h0, h1, hγ, hlen⟩
          have hstay : ∀ τ ∈ Set.Icc (0 : ℝ) 1, γ τ ∈ slb m a b :=
            path_stays_in_slab m haa' hab' hbb' hlen_ab w hw_smooth hw_per hw_pos hsc1_pos
              (fun θ hθ => by rw [sq_sqrt hc₁.le]; exact hlo θ hθ) hγ (h0.symm ▸ hp)
              (hlen.trans (hr2.trans_le (min_le_left _ _)))
          have hplen_le : rPL (gBs m) γ 0 1 ≤
              ofR (sqrt c₁)⁻¹ * rPL gw γ 0 1 := by
            rw [riemPathLen_eq_lintegral, riemPathLen_eq_lintegral,
              ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine MeasureTheory.setLIntegral_mono' measurableSet_Icc fun τ hτ => ?_
            rw [hnorm_scale (γ τ) (hstay τ hτ), ← ENNReal.ofReal_mul (inv_nonneg.mpr hsc1_pos.le)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hge : sqrt c₁ ≤ sqrt (w (sTh m a b (γ τ))) := by
              refine sqrt_le_sqrt (hlo _ ?_)
              rcases hstay τ hτ with ⟨x, hx, hxq⟩; rw [slabTheta_eq m hlen_ab hx hxq]; exact hx
            have h1_le : 1 ≤ (sqrt c₁)⁻¹ * sqrt (w (sTh m a b (γ τ))) :=
              (inv_mul_cancel₀ hsc1_pos.ne') ▸ mul_le_mul_of_nonneg_left hge
                (inv_nonneg.mpr hsc1_pos.le)
            rw [← mul_assoc]
            simpa only [one_mul] using mul_le_mul_of_nonneg_right h1_le (riemNorm_nonneg _ _ _)
          calc riemDist (gBs m) p q ≤ rPL (gBs m) γ 0 1 :=
                riemDist_le_pathLen (gBs m) hγ.contMDiffOn h0 h1 zero_le_one
            _ ≤ ofR (sqrt c₁)⁻¹ * r := hplen_le.trans (mul_le_mul_of_nonneg_left hlen.le bot_le)
            _ ≤ ofR (sqrt c₁)⁻¹ * (z / ofR (sqrt c₁)⁻¹) :=
                mul_le_mul_of_nonneg_left (hr2.le.trans (min_le_right _ _)) bot_le
            _ = z := ENNReal.mul_div_cancel hsc1_e.ne' ENNReal.ofReal_ne_top)
      simp only [Set.image_id, hpow1] at h
      calc ofR (c₁ ^ 3) * rHs (gBs m) (slb m a' b')
          ≤ ofR (c₁ ^ 3) * (ofR ((c₁ ^ 3)⁻¹) * rHs gw (slb m a' b')) :=
            mul_le_mul_of_nonneg_left h bot_le
        _ = rHs gw (slb m a' b') := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_pos hc₁ 3).le,
              mul_inv_cancel₀ (pow_pos hc₁ 3).ne', ENNReal.ofReal_one, one_mul]
    exact ⟨hlower, hupper⟩
  let S : ℕ → Set (Mf m) := fun n =>
    slb m (a + (b - a) / ((n : ℝ) + 3)) (b - (b - a) / ((n : ℝ) + 3))
  have hmono : Monotone S := by
    intro i j hij p ⟨x, hx, hxq⟩
    have hle : (b - a) / ((j : ℝ) + 3) ≤ (b - a) / ((i : ℝ) + 3) :=
      div_le_div_of_nonneg_left (sub_pos.mpr hab).le (by linarith [Nat.cast_nonneg (α := ℝ) i])
        (by linarith [show (i : ℝ) ≤ (j : ℝ) by exact_mod_cast hij])
    exact ⟨x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, hxq⟩
  have hunion : (⋃ n : ℕ, S n) = slb m a b := by
    ext p; constructor
    · rintro ⟨_, ⟨n, rfl⟩, x, hx, hxq⟩
      have hd : 0 < (b - a) / ((n : ℝ) + 3) :=
        div_pos (sub_pos.mpr hab) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ⟨x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, hxq⟩
    · rintro ⟨x, hx, hxq⟩; let δ := min (x.1 - a) (b - x.1)
      have hδ : 0 < δ := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
      rcases exists_nat_gt ((b - a) / δ) with ⟨n, hn⟩
      have hlt : (b - a) / ((n : ℝ) + 3) < δ := by
        rw [div_lt_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])]
        have h1 : b - a < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn; nlinarith
      exact Set.mem_iUnion.mpr ⟨n, x,
        ⟨by linarith [min_le_left (x.1 - a) (b - x.1)],
         by linarith [min_le_right (x.1 - a) (b - x.1)]⟩, hxq⟩
  have hS_bd : ∀ n : ℕ, ofR (c₁ ^ 3) * rHs (gBs m) (S n) ≤ rHs gw (S n) ∧
      rHs gw (S n) ≤ ofR (c₂ ^ 3) * rHs (gBs m) (S n) := fun n => by
    have hd : 0 < (b - a) / ((n : ℝ) + 3) :=
      div_pos (sub_pos.mpr hab) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hd3 : (b - a) / ((n : ℝ) + 3) ≤ (b - a) / 3 :=
      div_le_div_of_nonneg_left (sub_pos.mpr hab).le (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact hinner _ _ (by linarith) (by linarith) (by linarith)
  have ht_base : Tendsto (fun n => rHs (gBs m) (S n)) atTop
      (nhds (rHs (gBs m) (slb m a b))) := by
    rw [← hunion]; exact MeasureTheory.tendsto_measure_iUnion_atTop hmono
  have ht_gw : Tendsto (fun n => rHs gw (S n)) atTop
      (nhds (rHs gw (slb m a b))) := by
    rw [← hunion]; exact MeasureTheory.tendsto_measure_iUnion_atTop hmono
  exact ⟨le_of_tendsto_of_tendsto
      (ENNReal.Tendsto.const_mul ht_base (Or.inr ENNReal.ofReal_ne_top)) ht_gw
      (Eventually.of_forall fun n => (hS_bd n).1),
    le_of_tendsto_of_tendsto ht_gw
      (ENNReal.Tendsto.const_mul ht_base (Or.inr ENNReal.ofReal_ne_top))
      (Eventually.of_forall fun n => (hS_bd n).2)⟩
private def sPt (m : ℕ) (c d : ℝ) (E : Set (ℝ × ℝ)) : Set (Mf m) :=
  { p | p.1 ∈ sMk m '' { x : ℝ × ℝ × ℝ | c < x.1 ∧ x.1 < d ∧ (x.2.1, x.2.2) ∈ E } }
private def smallEuclid (W : Set (ℝ × ℝ)) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 < 1
private lemma slabPatch_inj (m : ℕ) {c d : ℝ} (hlen : d - c ≤ 1) {W : Set (ℝ × ℝ)}
    (hW : smallEuclid W) {x y : ℝ × ℝ × ℝ}
    (hx : c < x.1 ∧ x.1 < d ∧ (x.2.1, x.2.2) ∈ W)
    (hy : c < y.1 ∧ y.1 < d ∧ (y.2.1, y.2.2) ∈ W)
    (heq : sMk m x = sMk m y) : x = y := by
  rcases slab_theta_unique m hlen ⟨hx.1, hx.2.1⟩ ⟨hy.1, hy.2.1⟩ heq with ⟨h1, p1, q1, hact⟩
  have h21 : y.2.1 - x.2.1 = (lVc m p1 q1).1 := by
    have := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hact
    simp only [solAct, Int.cast_zero, zero_mul, exp_zero, one_mul] at this; linarith
  have h22 : y.2.2 - x.2.2 = (lVc m p1 q1).2 := by
    have := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hact
    simp only [solAct, Int.cast_zero, zero_mul, neg_zero, exp_zero, one_mul] at this; linarith
  have hlt1 : (lVc m p1 q1).1 ^ 2 + (lVc m p1 q1).2 ^ 2 < 1 := by
    rw [← h21, ← h22]; exact hW _ hy.2.2 _ hx.2.2
  have hpq : p1 = 0 ∧ q1 = 0 := by
    by_contra hne
    have hor : p1 ≠ 0 ∨ q1 ≠ 0 := by
      by_cases hp : p1 = 0
      · exact Or.inr fun hq => hne ⟨hp, hq⟩
      · exact Or.inl hp
    linarith [latVec_norm_sq_ge_one m hor]
  rcases hpq with ⟨rfl, rfl⟩; have hl0 : lVc m 0 0 = (0, 0) := by unfold lVc lLn; simp
  rw [hact]; simp [solAct, hl0]
private lemma isOpen_slabPatch (m : ℕ) (c d : ℝ) {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    IsOpen (sPt m c d U) :=
  ((oqm_s m).isOpenMap _ ((isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        (hU.preimage continuous_snd)))).preimage continuous_fst
private lemma measurableSet_slabPatch (m : ℕ) {c d : ℝ} (hc : c < d) (hlen : d - c ≤ 1)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hU_sm : smallEuclid U)
    {E : Set (ℝ × ℝ)} (hE_sub : E ⊆ U) (hE_meas : MeasurableSet E) :
    MeasurableSet (sPt m c d E) ∧
    ∃ coord : Mf m → ℝ × ℝ, Measurable coord ∧
      (∀ p {x : ℝ × ℝ × ℝ}, c < x.1 → x.1 < d → (x.2.1, x.2.2) ∈ U → sMk m x = p.1 →
        coord p = (x.2.1, x.2.2)) ∧
      sPt m c d E = sPt m c d U ∩ coord ⁻¹' E := by
  let coord : Mf m → ℝ × ℝ := fun p =>
    @dite _ (p ∈ sPt m c d U) (Classical.propDecidable _)
      (fun h => ((Classical.choose h).2.1, (Classical.choose h).2.2)) (fun _ => (0, 0))
  have hcoord_eq : ∀ p {x : ℝ × ℝ × ℝ}, c < x.1 → x.1 < d → (x.2.1, x.2.2) ∈ U →
      sMk m x = p.1 → coord p = (x.2.1, x.2.2) := by
    intro p x hx1 hx2 hxU hxp; have hmem : p ∈ sPt m c d U := ⟨x, ⟨hx1, hx2, hxU⟩, hxp⟩
    simp only [coord, dif_pos hmem]; have hspec := Classical.choose_spec hmem
    have heq := slabPatch_inj m hlen hU_sm hspec.1 ⟨hx1, hx2, hxU⟩ (hspec.2.trans hxp.symm)
    rw [heq]
  have hcontOn : ContinuousOn coord (sPt m c d U) := by
    rw [continuousOn_open_iff (isOpen_slabPatch m c d hU_open)]; intro V hV
    have heq : sPt m c d U ∩ coord ⁻¹' V = sPt m c d (U ∩ V) := by
      ext p; constructor
      · rintro ⟨⟨x, ⟨hx1, hx2, hxU⟩, hxp⟩, hpV⟩
        rw [Set.mem_preimage, hcoord_eq p hx1 hx2 hxU hxp] at hpV
        exact ⟨x, ⟨hx1, hx2, hxU, hpV⟩, hxp⟩
      · rintro ⟨x, ⟨hx1, hx2, hxU, hxV⟩, hxp⟩; refine ⟨⟨x, ⟨hx1, hx2, hxU⟩, hxp⟩, ?_⟩
        rw [Set.mem_preimage, hcoord_eq p hx1 hx2 hxU hxp]; exact hxV
    rw [heq]; exact isOpen_slabPatch m c d (hU_open.inter hV)
  have hmeas_coord : Measurable coord := by
    intro A hA
    have hsplit : coord ⁻¹' A =
        (sPt m c d U ∩ coord ⁻¹' A) ∪ ((sPt m c d U)ᶜ ∩ coord ⁻¹' A) := by
      ext p; by_cases hp : p ∈ sPt m c d U <;> simp [hp]
    rw [hsplit]; refine MeasurableSet.union ?_ ?_
    · have himg : sPt m c d U ∩ coord ⁻¹' A =
          Subtype.val '' ((Set.domRestrict (sPt m c d U) coord) ⁻¹' A) := by
        ext p; constructor
        · rintro ⟨hp, hpA⟩; exact ⟨⟨p, hp⟩, hpA, rfl⟩
        · rintro ⟨⟨q, hq⟩, hqA, rfl⟩; exact ⟨hq, hqA⟩
      rw [himg]
      exact MeasurableSet.subtype_image (isOpen_slabPatch m c d hU_open).measurableSet
        ((continuousOn_iff_continuous_domRestrict.mp hcontOn).measurable hA)
    · by_cases h0 : ((0 : ℝ), (0 : ℝ)) ∈ A
      · have h2 : (sPt m c d U)ᶜ ∩ coord ⁻¹' A = (sPt m c d U)ᶜ := by
          ext p; constructor
          · exact fun h => h.1
          · intro hp; have hnp : p ∉ sPt m c d U := hp; refine ⟨hp, ?_⟩
            change coord p ∈ A; simp only [coord, dif_neg hnp]; exact h0
        rw [h2]; exact (isOpen_slabPatch m c d hU_open).measurableSet.compl
      · have h2 : (sPt m c d U)ᶜ ∩ coord ⁻¹' A = ∅ := by
          ext p; constructor
          · rintro ⟨hp, hpA⟩; have hnp : p ∉ sPt m c d U := hp
            change coord p ∈ A at hpA; simp only [coord, dif_neg hnp] at hpA; exact h0 hpA
          · exact False.elim
        rw [h2]; exact MeasurableSet.empty
  have hpre : sPt m c d E = sPt m c d U ∩ coord ⁻¹' E := by
    ext p; constructor
    · rintro ⟨x, ⟨hx1, hx2, hxE⟩, hxp⟩; refine ⟨⟨x, ⟨hx1, hx2, hE_sub hxE⟩, hxp⟩, ?_⟩
      rw [Set.mem_preimage, hcoord_eq p hx1 hx2 (hE_sub hxE) hxp]; exact hxE
    · rintro ⟨⟨x, ⟨hx1, hx2, hxU⟩, hxp⟩, hpE⟩
      rw [Set.mem_preimage, hcoord_eq p hx1 hx2 hxU hxp] at hpE; exact ⟨x, ⟨hx1, hx2, hpE⟩, hxp⟩
  have _ := hc
  exact ⟨hpre ▸ (isOpen_slabPatch m c d hU_open).measurableSet.inter (hmeas_coord hE_meas), coord,
    hmeas_coord, hcoord_eq, hpre⟩
private lemma gBs_aff (m : ℕ) (δ : ℝ) (v : ℝ × ℝ) {f : Mf m → Mf m}
    {q : Mf m} {x : ℝ × ℝ × ℝ} (hxq : sMk m x = q.1)
    (hloc : ∀ᶠ r in nhds q, ∀ y : ℝ × ℝ × ℝ, y ∈ sBl x (1 / 4) → sMk m y = r.1 →
      f r = (sMk m (y.1 + δ, exp (δ * lam m) * y.2.1 + v.1,
        exp (-(δ * lam m)) * y.2.2 + v.2), r.2)) :
    ContMDiffAt I6 I6 1 f q ∧
    ∀ u : TangentSpace I6 q, rNm (gBs m) (f q) (mfderiv I6 I6 f q u) =
      rNm (gBs m) q u := by
  let s : ℝ := exp (δ * lam m); let sinv : ℝ := exp (-(δ * lam m))
  let Φsol : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun y => (y.1 + δ, s * y.2.1 + v.1, sinv * y.2.2 + v.2)
  let Φ : Model 6 → Model 6 := fun z => pk6 (Φsol (uSl z)) (uSp z)
  let euc := EuclideanSpace.equiv (Fin 6) ℝ
  let Lcoord : Fin 6 → (Model 6 →L[ℝ] ℝ) := fun i =>
    if i = 0 then (epr 0)
    else if i = 1 then s • (epr 1)
    else if i = 2 then sinv • (epr 2)
    else (epr i)
  let LΦ : Model 6 →L[ℝ] Model 6 :=
    euc.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi Lcoord)
  have hLΦ_apply : ∀ (z : Model 6) (i : Fin 6), LΦ z i = Lcoord i z := fun _ _ => rfl
  have hΦ_fderiv : ∀ z : Model 6, HasFDerivAt Φ LΦ z := fun z => by
    have hpi : HasFDerivAt (fun y : Model 6 => euc (Φ y)) (ContinuousLinearMap.pi Lcoord) z := by
      rw [hasFDerivAt_pi]; intro i
      fin_cases i
      · simpa [Φ, Φsol, pk6, uSl, Lcoord, euc] using
          ((epr 0).hasFDerivAt (x := z)).add_const δ
      · simpa [Φ, Φsol, pk6, uSl, Lcoord, euc] using
          (((epr 1).hasFDerivAt (x := z)).const_mul s).add_const v.1
      · simpa [Φ, Φsol, pk6, uSl, Lcoord, euc] using
          (((epr 2).hasFDerivAt (x := z)).const_mul sinv).add_const v.2
      · simpa [Φ, pk6, uSp, Lcoord, euc] using
          (epr 3).hasFDerivAt (x := z)
      · simpa [Φ, pk6, uSp, Lcoord, euc] using
          (epr 4).hasFDerivAt (x := z)
      · simpa [Φ, pk6, uSp, Lcoord, euc] using
          (epr 5).hasFDerivAt (x := z)
    exact euc.symm.toContinuousLinearMap.hasFDerivAt.comp z hpi
  have hΦ_smooth : ContDiff ℝ ↑(⊤ : ℕ∞) Φ := by
    have hpi : ContDiff ℝ ↑(⊤ : ℕ∞) (fun y : Model 6 => euc (Φ y)) := by
      rw [contDiff_pi]; intro i
      have hc : ∀ j : Fin 6, ContDiff ℝ ↑(⊤ : ℕ∞) (fun z : Model 6 => z j) :=
        fun j => (epr j).contDiff
      fin_cases i
      · exact (hc 0).add contDiff_const
      · exact (contDiff_const.mul (hc 1)).add contDiff_const
      · exact (contDiff_const.mul (hc 2)).add contDiff_const
      · exact hc 3
      · exact hc 4
      · exact hc 5
    exact euc.symm.contDiff.comp hpi
  let sh := sphHemisphere q.2; let e₁ := mCh m x sh; let e₂ := mCh m (Φsol x) sh
  have hq_e₁ : q ∈ e₁.source := by
    refine ⟨⟨x, mem_solBall_self x (by norm_num), hxq⟩, ?_⟩
    unfold sh sphHemisphere
    by_cases h : 0 ≤ q.2.1 3
    · rw [if_pos h]; change 1 + (1 : ℝ) * q.2.1 3 ≠ 0; linarith
    · rw [if_neg h]; change 1 + (-1 : ℝ) * q.2.1 3 ≠ 0; linarith
  have he₁_mem : e₁ ∈ atlas (Model 6) (Mf m) := ⟨x, sh, rfl⟩
  have he₂_mem : e₂ ∈ atlas (Model 6) (Mf m) := ⟨Φsol x, sh, rfl⟩
  have hfq : f q = (sMk m (Φsol x), q.2) :=
    hloc.self_of_nhds x (mem_solBall_self x (by norm_num)) hxq
  have hfq_e₂ : f q ∈ e₂.source := by
    rw [hfq]; exact ⟨⟨Φsol x, mem_solBall_self _ (by norm_num), rfl⟩, hq_e₁.2⟩
  have hev_f : f =ᶠ[nhds q] fun r => e₂.symm (Φ (e₁ r)) := by
    have hball_open : IsOpen { z : Model 6 | uSl z ∈ sBl x (1 / 4) } := by
      have hu : Continuous (uSl : Model 6 → ℝ × ℝ × ℝ) := ((epr 0).continuous).prodMk
          (((epr 1).continuous).prodMk ((epr 2).continuous))
      exact (isOpen_solBall x (1 / 4)).preimage hu
    have hq_ball : uSl (e₁ q) ∈ sBl x (1 / 4) := by
      have he1x : uSl (e₁ q) = x := by
        have h1 : uSl (e₁ q) ∈ sBl x (1 / 2) := by have := e₁.map_source hq_e₁; rwa [mCt] at this
        have h2 : sMk m (uSl (e₁ q)) = q.1 := congrArg Prod.fst (e₁.left_inv hq_e₁)
        exact s_inj m x h1 (mem_solBall_self x (by norm_num)) (h2.trans hxq.symm)
      rw [he1x]; exact mem_solBall_self x (by norm_num)
    filter_upwards [hloc, (e₁.continuousOn.isOpen_inter_preimage e₁.open_source
      hball_open).mem_nhds ⟨hq_e₁, hq_ball⟩] with r hr ⟨hr_src, hr_b⟩
    have hr_eq := e₁.left_inv hr_src
    have hr_sol : sMk m (uSl (e₁ r)) = r.1 := congrArg Prod.fst hr_eq
    have hr_sph : (sSt sh).symm (uSp (e₁ r)) = r.2 := congrArg Prod.snd hr_eq
    rw [hr (uSl (e₁ r)) hr_b hr_sol, mCs]
    have hu1 : uSl (Φ (e₁ r)) = Φsol (uSl (e₁ r)) := by simp [Φ, pk6, uSl]
    have hu2 : uSp (Φ (e₁ r)) = uSp (e₁ r) := by ext i; fin_cases i <;> simp [Φ, pk6, uSp]
    rw [hu1, hu2, hr_sph]
  have hcmd_f : ContMDiffAt I6
      I6 1 f q := by
    have h1 : ContMDiffAt I6 I6 1 e₁ q := (contMDiffAt_of_mem_maximalAtlas (n := ↑(⊤ : ℕ∞))
        (StructureGroupoid.subset_maximalAtlas _ he₁_mem) hq_e₁).of_le (WithTop.coe_le_coe.mpr
          le_top)
    have hΦ_tgt : Φ (e₁ q) ∈ e₂.target := by
      rw [mCt]
      have he1x : uSl (e₁ q) = x := s_inj m x (by have := e₁.map_source hq_e₁; rwa [mCt] at this)
          (mem_solBall_self x (by norm_num))
          ((congrArg Prod.fst (e₁.left_inv hq_e₁)).trans hxq.symm)
      have hu : uSl (Φ (e₁ q)) = Φsol x := by rw [← he1x]; simp [Φ, pk6, uSl]
      change uSl (Φ (e₁ q)) ∈ sBl (Φsol x) (1 / 2); rw [hu]; exact mem_solBall_self _ (by norm_num)
    have h2 : ContMDiffAt I6 I6 1 e₂.symm (Φ (e₁ q)) :=
      (contMDiffAt_symm_of_mem_maximalAtlas (n := ↑(⊤ : ℕ∞))
        (StructureGroupoid.subset_maximalAtlas _ he₂_mem) hΦ_tgt).of_le (WithTop.coe_le_coe.mpr
          le_top)
    exact (h2.comp q ((hΦ_smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contMDiff.contMDiffAt.comp
      q h1)).congr_of_eventuallyEq hev_f
  refine ⟨hcmd_f, fun u => ?_⟩
  have hchart_norm : ∀ (r : Mf m) (b : ℝ × ℝ × ℝ) (s0 : Bool) (hr : r ∈ (mCh m b s0).source)
      (w0 : TangentSpace I6 r),
      let er := mCh m b s0; let w' : Model 6 := mfderiv I6 I6 er r w0
      rNm (gBs m) r w0 =
        sqrt (∑ i : Fin 6, w' i ^ 2 * dBs m (er r) i) := by
    intro r b s0 hr w0 er w'; let cr := chartAt (Model 6) r
    have hrm : er r ∈ (er.symm.trans cr).source := by
      refine ⟨er.map_source hr, ?_⟩
      change er.symm (er r) ∈ cr.source; rw [er.left_inv hr]; exact mem_chart_source _ r
    rcases chart_mem_atlas (Model 6) r with ⟨br, sr, hbr⟩
    have hrm' : er r ∈ ((mCh m b s0).symm.trans (mCh m br sr)).source := by
      simpa only [er, cr, hbr] using hrm
    rcases ex_tM m b br s0 sr hrm' with ⟨g0, hsph, hev⟩
    have hev_cr' : cr =ᶠ[nhds r] fun r' => trM m g0 (s0 != sr) (er r') := by
      have hpre : er ⁻¹' { z | (er.symm.trans cr) z = trM m g0 (s0 != sr) z } ∈ nhds r :=
        (er.continuousAt hr).preimage_mem_nhds (by
          filter_upwards [hev] with z hz; simpa only [er, cr, hbr] using hz)
      filter_upwards [er.open_source.mem_nhds hr, hpre] with r' hr1 hr2
      have htr : (er.symm.trans cr) (er r') = cr r' := by
        simp only [OpenPartialHomeomorph.trans_apply, er.left_inv hr1]
      exact htr.symm.trans hr2
    have hcr_eq : cr r = trM m g0 (s0 != sr) (er r) := hev_cr'.self_of_nhds
    have hmd_er : MDifferentiableAt I6 I6 er r := (contMDiffAt_of_mem_maximalAtlas (n := ↑(⊤ : ℕ∞))
        (StructureGroupoid.subset_maximalAtlas _ (show er ∈ atlas (Model 6) (Mf m) from
          ⟨b, s0, rfl⟩)) hr).mdifferentiableAt (by simp)
    have hmd_tr : MDifferentiableAt I6 I6 (trM m g0 (s0 != sr)) (er r) :=
      (contDiffAt_transMap m g0 (s0 != sr)
        (fun hb => hsph (bne_iff_ne.mp hb))).contMDiffAt.mdifferentiableAt (by simp)
    have hcr_d : mfderiv I6 I6
        cr r w0 = fderiv ℝ (trM m g0 (s0 != sr)) (er r) w' := by
      rw [hev_cr'.mfderiv_eq]; change mfderiv _ _ (trM m g0 (s0 != sr) ∘ er) r w0 = _
      rw [mfderiv_comp r hmd_tr hmd_er, mfderiv_eq_fderiv (f := trM m g0 (s0 != sr))]; rfl
    have hbn := rNm_ch m (fun _ => 1) contDiff_const (fun _ => rfl)
      (fun _ => one_pos) r r (mem_chart_source _ r) w0
    change rNm (mkD m (fun _ => 1) _ _ _) r w0 = _; rw [hbn, one_mul]; congr 1
    have hiso := fd_tM m (w := fun _ => 1) (fun _ _ => rfl) g0 (s0 != sr)
      (z := er r) (fun hb => hsph (bne_iff_ne.mp hb)) w' w'
    simp only [one_mul] at hiso; rw [hcr_d, hcr_eq]
    refine (sum_congr rfl fun i _ => ?_).trans (hiso.trans (sum_congr rfl fun i _ => by ring))
    ring
  have hΦ_tgt : Φ (e₁ q) ∈ e₂.target := by
    rw [mCt]
    have he1x : uSl (e₁ q) = x := s_inj m x (by have := e₁.map_source hq_e₁; rwa [mCt] at this)
        (mem_solBall_self x (by norm_num))
        ((congrArg Prod.fst (e₁.left_inv hq_e₁)).trans hxq.symm)
    have hu : uSl (Φ (e₁ q)) = Φsol x := by rw [← he1x]; simp [Φ, pk6, uSl]
    change uSl (Φ (e₁ q)) ∈ sBl (Φsol x) (1 / 2); rw [hu]; exact mem_solBall_self _ (by norm_num)
  have he2_fq : e₂ (f q) = Φ (e₁ q) := by rw [hev_f.self_of_nhds, e₂.right_inv hΦ_tgt]
  have hev_e2f : (e₂ ∘ f) =ᶠ[nhds q] (Φ ∘ e₁) := by
    have hpre : (fun r => Φ (e₁ r)) ⁻¹' e₂.target ∈ nhds q :=
      (hΦ_smooth.continuous.continuousAt.comp (e₁.continuousAt hq_e₁)).preimage_mem_nhds
        (e₂.open_target.mem_nhds hΦ_tgt)
    filter_upwards [hev_f, hpre] with r hr hrt
    simp only [Function.comp_apply, hr, e₂.right_inv hrt]
  have hmd_e1 : MDifferentiableAt I6 I6 e₁ q := (contMDiffAt_of_mem_maximalAtlas (n := ↑(⊤ : ℕ∞))
      (StructureGroupoid.subset_maximalAtlas _ he₁_mem) hq_e₁).mdifferentiableAt (by simp)
  have hmd_e2 : MDifferentiableAt I6 I6 e₂ (f q) :=
    (contMDiffAt_of_mem_maximalAtlas (n := ↑(⊤ : ℕ∞))
      (StructureGroupoid.subset_maximalAtlas _ he₂_mem) hfq_e₂).mdifferentiableAt (by simp)
  set w' : Model 6 := mfderiv I6 I6 e₁ q u
  have hw2 : mfderiv I6 I6 e₂ (f q) (mfderiv I6 I6 f q u) =
      LΦ w' := by
    have h1 := mfderiv_comp q hmd_e2 (hcmd_f.mdifferentiableAt one_ne_zero)
    have h2 := mfderiv_comp q (hΦ_smooth.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) hmd_e1
    have h3 := congrArg (fun L => L u) ((h1.symm.trans hev_e2f.mfderiv_eq).trans h2)
    change (mfderiv _ _ e₂ (f q) ∘L mfderiv _ _ f q) u = _
    rw [h3, coe_comp, Function.comp_apply, mfderiv_eq_fderiv (f := Φ), (hΦ_fderiv (e₁ q)).fderiv]
    rfl
  rw [hchart_norm (f q) (Φsol x) sh hfq_e₂ _, hchart_norm q x sh hq_e₁ u, hw2, he2_fq]; congr 1
  refine sum_congr rfl fun i _ => ?_
  have hsq_eq : sq3 (uSp (Φ (e₁ q))) = sq3 (uSp (e₁ q)) := by simp [sq3, Φ, pk6, uSp]
  have hΦ0 : Φ (e₁ q) 0 = e₁ q 0 + δ := by simp [Φ, Φsol, pk6, uSl]
  fin_cases i
  · change (w' 0) ^ 2 * 1 = (w' 0) ^ 2 * 1; rfl
  · change (s * w' 1) ^ 2 * exp (-2 * lam m * Φ (e₁ q) 0) =
      w' 1 ^ 2 * exp (-2 * lam m * e₁ q 0)
    rw [hΦ0, show -2 * lam m * (e₁ q 0 + δ) = -2 * lam m * e₁ q 0 + (-2 * (δ * lam m)) by ring,
      exp_add, mul_pow]
    simp only [s, ← exp_nat_mul]
    have hcancel : exp ((2 : ℕ) * (δ * lam m)) * exp (-2 * (δ * lam m)) = 1 := by
      rw [← exp_add]; convert exp_zero; push_cast; ring
    linear_combination w' 1 ^ 2 * exp (-2 * lam m * e₁ q 0) * hcancel
  · change (sinv * w' 2) ^ 2 * exp (2 * lam m * Φ (e₁ q) 0) =
      w' 2 ^ 2 * exp (2 * lam m * e₁ q 0)
    rw [hΦ0, show 2 * lam m * (e₁ q 0 + δ) = 2 * lam m * e₁ q 0 + 2 * (δ * lam m) by ring, exp_add,
      mul_pow]
    simp only [sinv, ← exp_nat_mul]
    have hcancel : exp ((2 : ℕ) * -(δ * lam m)) * exp (2 * (δ * lam m)) = 1 := by
      rw [← exp_add]; convert exp_zero; push_cast; ring
    linear_combination w' 2 ^ 2 * exp (2 * lam m * e₁ q 0) * hcancel
  · change w' 3 ^ 2 * (4 * radSq m / (1 + sq3 (uSp (Φ (e₁ q)))) ^ 2) =
      w' 3 ^ 2 * (4 * radSq m / (1 + sq3 (uSp (e₁ q))) ^ 2); rw [hsq_eq]
  · change w' 4 ^ 2 * (4 * radSq m / (1 + sq3 (uSp (Φ (e₁ q)))) ^ 2) =
      w' 4 ^ 2 * (4 * radSq m / (1 + sq3 (uSp (e₁ q))) ^ 2); rw [hsq_eq]
  · change w' 5 ^ 2 * (4 * radSq m / (1 + sq3 (uSp (Φ (e₁ q)))) ^ 2) =
      w' 5 ^ 2 * (4 * radSq m / (1 + sq3 (uSp (e₁ q))) ^ 2); rw [hsq_eq]
private lemma rHs_shift (m : ℕ) {c d : ℝ} (hcd : c < d)
    (hlen : d - c ≤ 1) (v : ℝ × ℝ) (E : Set (ℝ × ℝ)) :
    rHs (gBs m) (sPt m c d ((fun u : ℝ × ℝ => (u.1 + v.1, u.2 + v.2)) '' E)) =
      rHs (gBs m) (sPt m c d E) := by
  have hle : ∀ (w0 : ℝ × ℝ) (A : Set (ℝ × ℝ)), rHs (gBs m)
        (sPt m c d ((fun u : ℝ × ℝ => (u.1 + w0.1, u.2 + w0.2)) '' A)) ≤
      rHs (gBs m) (sPt m c d A) := by
    intro w0 A
    let f : Mf m → Mf m := fun p =>
      @dite _ (p ∈ slb m c d) (Classical.propDecidable _)
        (fun h => (sMk m ((Classical.choose h).1, (Classical.choose h).2.1 + w0.1,
          (Classical.choose h).2.2 + w0.2), p.2)) (fun _ => p)
    have hf_eq : ∀ (p : Mf m) (x : ℝ × ℝ × ℝ), c < x.1 → x.1 < d → sMk m x = p.1 →
        f p = (sMk m (x.1, x.2.1 + w0.1, x.2.2 + w0.2), p.2) := by
      intro p x hx1 hx2 hxp; have hmem : p ∈ slb m c d := ⟨x, ⟨hx1, hx2⟩, hxp⟩
      have hfp : f p = (sMk m ((Classical.choose hmem).1, (Classical.choose hmem).2.1 + w0.1,
          (Classical.choose hmem).2.2 + w0.2), p.2) := dif_pos hmem
      rw [hfp]; have hspec := Classical.choose_spec hmem
      rcases slab_theta_unique m hlen ⟨hx1, hx2⟩ hspec.1 (hxp.trans hspec.2.symm) with
        ⟨_, p1, q1, hact⟩
      congr 1
      refine (Quotient.sound (s := sRl m) ⟨(0, p1, q1), ?_⟩).symm
      simp only [solAct, Int.cast_zero, add_zero, zero_mul, neg_zero, exp_zero, one_mul] at hact ⊢
      refine Prod.ext (congrArg Prod.fst hact).symm (Prod.ext ?_ ?_)
      · have := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hact; dsimp at this ⊢; linarith
      · have := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hact; dsimp at this ⊢; linarith
    have hf_isom : ∀ q ∈ slb m c d, ContMDiffAt I6 I6 1 f q ∧ ∀ u : TangentSpace I6 q,
          rNm (gBs m) (f q) (mfderiv I6 I6 f q u) =
          rNm (gBs m) q u := by
      intro q ⟨x, hx, hxq⟩
      have hloc : ∀ᶠ r in nhds q, ∀ y : ℝ × ℝ × ℝ, y ∈ sBl x (1 / 4) → sMk m y = r.1 →
          f r = (sMk m (y.1 + 0, exp (0 * lam m) * y.2.1 + w0.1,
            exp (-(0 * lam m)) * y.2.2 + w0.2), r.2) := by
        let rad : ℝ := min (1 / 4) (min (x.1 - c) (d - x.1))
        have hrad : 0 < rad := lt_min (by norm_num) (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
        have hopen : IsOpen { r : Mf m | r.1 ∈ sMk m '' sBl x rad } :=
          ((oqm_s m).isOpenMap _ (isOpen_solBall x rad)).preimage continuous_fst
        filter_upwards [hopen.mem_nhds ⟨x, mem_solBall_self x hrad, hxq⟩] with r ⟨y₀, hy₀, hy₀r⟩
          y hy hyr
        have hy₀_half : y₀ ∈ sBl x (1 / 2) :=
          ⟨hy₀.1.trans_le ((min_le_left _ _).trans (by norm_num)),
           hy₀.2.trans_le (by nlinarith [min_le_left (1 / 4 : ℝ) (min (x.1 - c) (d - x.1))])⟩
        have hy_half : y ∈ sBl x (1 / 2) := ⟨hy.1.trans (by norm_num), hy.2.trans (by norm_num)⟩
        have hyeq : y = y₀ := s_inj m x hy_half hy₀_half (hyr.trans hy₀r.symm); subst hyeq
        rcases abs_lt.mp (hy₀.1.trans_le (min_le_right _ _)) with ⟨h1, h2⟩
        have hmin1 := min_le_left (x.1 - c) (d - x.1)
        have hmin2 := min_le_right (x.1 - c) (d - x.1)
        simpa using hf_eq r y (by linarith) (by linarith) hyr
      exact gBs_aff m 0 w0 hxq hloc
    have hsub_le : ∀ (c' d' : ℝ), c < c' → c' < d' → d' < d → rHs (gBs m)
          (sPt m c' d' ((fun u : ℝ × ℝ => (u.1 + w0.1, u.2 + w0.2)) '' A)) ≤
        rHs (gBs m) (sPt m c' d' A) := by
      intro c' d' hcc' hcd' hdd'; let η : ℝ := min (c' - c) (d - d')
      have hη : 0 < η := lt_min (sub_pos.mpr hcc') (sub_pos.mpr hdd')
      have himg : f '' sPt m c' d' A =
          sPt m c' d' ((fun u : ℝ × ℝ => (u.1 + w0.1, u.2 + w0.2)) '' A) := by
        ext p; constructor
        · rintro ⟨q, ⟨x, ⟨hx1, hx2, hxA⟩, hxq⟩, rfl⟩
          rw [hf_eq q x (hcc'.trans hx1) (hx2.trans hdd') hxq]
          exact ⟨(x.1, x.2.1 + w0.1, x.2.2 + w0.2), ⟨hx1, hx2, (x.2.1, x.2.2), hxA, rfl⟩, rfl⟩
        · rintro ⟨x, ⟨hx1, hx2, u, huA, hux⟩, hxp⟩; let x₀ : ℝ × ℝ × ℝ := (x.1, u.1, u.2)
          refine ⟨(sMk m x₀, p.2), ⟨x₀, ⟨hx1, hx2, huA⟩, rfl⟩, ?_⟩
          rw [hf_eq (sMk m x₀, p.2) x₀ (hcc'.trans hx1) (hx2.trans hdd') rfl]
          have hxe : (x₀.1, x₀.2.1 + w0.1, x₀.2.2 + w0.2) = x := by
            refine Prod.ext rfl (Prod.ext ?_ ?_)
            · exact congrArg Prod.fst hux
            · exact congrArg Prod.snd hux
          exact Prod.ext (hxe.symm ▸ hxp) rfl
      have h := map_rHs (gBs m) (gBs m) f (sPt m c' d' A)
        (η := ofR (η / 2)) (ENNReal.ofReal_pos.mpr (half_pos hη)) one_pos
        (fun p hp q _ hpq => by
          have hp_sl : p ∈ slb m c' d' := by
            rcases hp with ⟨x, ⟨hx1, hx2, _⟩, hxp⟩; exact ⟨x, ⟨hx1, hx2⟩, hxp⟩
          have hlt : riemDist (gBs m) p q < ofR η :=
            hpq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη))
          dsimp only [ofR]; rw [ENNReal.ofReal_one, one_mul]
          refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
          rcases exists_path_of_riemDist_lt (gBs m) (lt_min hlt hr) with
            ⟨γ, h0, h1, hγ, hplen⟩
          have hstay : ∀ τ ∈ Set.Icc (0 : ℝ) 1, γ τ ∈ slb m c d :=
            path_stays_in_slab m hcc' hcd' hdd' hlen (fun _ => 1) contDiff_const
              (fun _ => rfl) (fun _ => one_pos) one_pos (fun _ _ => by norm_num) hγ
              (h0.symm ▸ hp_sl)
              (by rw [one_mul]; exact hplen.trans_le (min_le_left (ofR η) r))
          have hfγ : ContMDiffOn I1 I6 1 (f ∘ γ) (Set.Icc 0 1) := fun τ hτ =>
            ((hf_isom (γ τ) (hstay τ hτ)).1.comp τ hγ.contMDiffAt).contMDiffWithinAt
          have hplen_eq : rPL (gBs m) (f ∘ γ) 0 1 =
              rPL (gBs m) γ 0 1 := by
            rw [riemPathLen_eq_lintegral, riemPathLen_eq_lintegral]
            refine setLIntegral_congr_fun measurableSet_Icc fun τ hτ => ?_
            congr 1
            have hmc := congrArg (fun L => L (1 : ℝ))
              (mfderiv_comp τ ((hf_isom (γ τ) (hstay τ hτ)).1.mdifferentiableAt one_ne_zero)
                (hγ.contMDiffAt.mdifferentiableAt one_ne_zero))
            exact (congrArg (rNm (gBs m) (f (γ τ))) hmc).trans ((hf_isom (γ τ) (hstay τ hτ)).2 _)
          calc riemDist (gBs m) (f p) (f q)
              ≤ rPL (gBs m) (f ∘ γ) 0 1 :=
                riemDist_le_pathLen (gBs m) hfγ (congrArg f h0) (congrArg f h1) zero_le_one
            _ = rPL (gBs m) γ 0 1 := hplen_eq
            _ ≤ r := hplen.le.trans (min_le_right _ _))
      simpa only [himg, one_pow, ENNReal.ofReal_one, one_mul] using h
    let S1 : ℕ → Set (Mf m) := fun n =>
      sPt m (c + (d - c) / ((n : ℝ) + 3)) (d - (d - c) / ((n : ℝ) + 3)) A
    let S2 : ℕ → Set (Mf m) := fun n =>
      sPt m (c + (d - c) / ((n : ℝ) + 3)) (d - (d - c) / ((n : ℝ) + 3))
        ((fun u : ℝ × ℝ => (u.1 + w0.1, u.2 + w0.2)) '' A)
    have hmono : ∀ B : Set (ℝ × ℝ), Monotone (fun n : ℕ =>
        sPt m (c + (d - c) / ((n : ℝ) + 3)) (d - (d - c) / ((n : ℝ) + 3)) B) := by
      intro B i j hij p ⟨x, ⟨hx1, hx2, hxB⟩, hxp⟩
      have hle' : (d - c) / ((j : ℝ) + 3) ≤ (d - c) / ((i : ℝ) + 3) :=
        div_le_div_of_nonneg_left (sub_pos.mpr hcd).le (by linarith [Nat.cast_nonneg (α := ℝ) i])
          (by linarith [show (i : ℝ) ≤ (j : ℝ) by exact_mod_cast hij])
      exact ⟨x, ⟨by linarith, by linarith, hxB⟩, hxp⟩
    have hunion : ∀ B : Set (ℝ × ℝ), (⋃ n : ℕ,
        sPt m (c + (d - c) / ((n : ℝ) + 3)) (d - (d - c) / ((n : ℝ) + 3)) B) =
        sPt m c d B := by
      intro B; ext p; constructor
      · rintro ⟨_, ⟨n, rfl⟩, x, ⟨hx1, hx2, hxB⟩, hxp⟩
        have hd : 0 < (d - c) / ((n : ℝ) + 3) :=
          div_pos (sub_pos.mpr hcd) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        exact ⟨x, ⟨by linarith, by linarith, hxB⟩, hxp⟩
      · rintro ⟨x, ⟨hx1, hx2, hxB⟩, hxp⟩; let δ := min (x.1 - c) (d - x.1)
        have hδ : 0 < δ := lt_min (sub_pos.mpr hx1) (sub_pos.mpr hx2)
        rcases exists_nat_gt ((d - c) / δ) with ⟨n, hn⟩
        have hlt : (d - c) / ((n : ℝ) + 3) < δ := by
          rw [div_lt_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])]
          have h1 : d - c < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn; nlinarith
        exact Set.mem_iUnion.mpr ⟨n, x,
          ⟨by linarith [min_le_left (x.1 - c) (d - x.1)],
           by linarith [min_le_right (x.1 - c) (d - x.1)], hxB⟩, hxp⟩
    have ht1 : Tendsto (fun n => rHs (gBs m) (S1 n)) atTop
        (nhds (rHs (gBs m) (sPt m c d A))) := by
      rw [← hunion A]; exact MeasureTheory.tendsto_measure_iUnion_atTop (hmono A)
    have ht2 : Tendsto (fun n => rHs (gBs m) (S2 n)) atTop (nhds (rHs (gBs m)
          (sPt m c d ((fun u : ℝ × ℝ => (u.1 + w0.1, u.2 + w0.2)) '' A)))) := by
      rw [← hunion _]; exact MeasureTheory.tendsto_measure_iUnion_atTop (hmono _)
    refine le_of_tendsto_of_tendsto ht2 ht1 (Eventually.of_forall fun n => ?_)
    have hd : 0 < (d - c) / ((n : ℝ) + 3) :=
      div_pos (sub_pos.mpr hcd) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hd3 : (d - c) / ((n : ℝ) + 3) ≤ (d - c) / 3 :=
      div_le_div_of_nonneg_left (sub_pos.mpr hcd).le (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact hsub_le _ _ (by linarith) (by linarith) (by linarith)
  refine le_antisymm (hle v E) ?_
  have hback : (fun u : ℝ × ℝ => (u.1 + (-v.1), u.2 + (-v.2))) ''
      ((fun u : ℝ × ℝ => (u.1 + v.1, u.2 + v.2)) '' E) = E := by
    ext u; simp [← Set.image_comp]
  simpa only [hback] using hle (-v.1, -v.2) ((fun u : ℝ × ℝ => (u.1 + v.1, u.2 + v.2)) '' E)
private lemma lam_nonneg (m : ℕ) : 0 ≤ lam m := by
  unfold lam; refine mul_nonneg (by norm_num) (Real.log_nonneg ?_)
  unfold phi
  have h2 : (2 : ℝ) ≤ sqrt ((m : ℝ) ^ 2 + 4) := by
    rw [← sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
    exact sqrt_le_sqrt (by linarith [sq_nonneg (m : ℝ)])
  linarith [Nat.cast_nonneg (α := ℝ) m]
private lemma rHs_scale (m : ℕ) {c d δ' l₁ l₂ : ℝ}
    (hc0 : 0 ≤ c) (hcd : c < d) (hd1 : d ≤ 1) (_ : 0 ≤ c + δ') (_ : d + δ' ≤ 1)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hB_sm : smallEuclid (Set.Ioo 0 l₁ ×ˢ Set.Ioo 0 l₂)) :
    rHs (gBs m) (sPt m (c + δ') (d + δ') (Set.Ioo 0 (exp (δ' * lam m) * l₁) ×ˢ
          Set.Ioo 0 (exp (-(δ' * lam m)) * l₂))) ≤
    rHs (gBs m) (sPt m c d (Set.Ioo 0 l₁ ×ˢ Set.Ioo 0 l₂)) := by
    have hlen_cd : d - c ≤ 1 := by linarith
    let r₁ := exp (δ' * lam m); let r₂ := exp (-(δ' * lam m))
    let B : Set (ℝ × ℝ) := Set.Ioo 0 l₁ ×ˢ Set.Ioo 0 l₂
    have hB_open : IsOpen B := isOpen_Ioo.prod isOpen_Ioo; let W := sPt m c d B
    have hW_open : IsOpen W := isOpen_slabPatch m c d hB_open
    let f : Mf m → Mf m := fun p =>
      @dite _ (p ∈ W) (Classical.propDecidable _)
        (fun hp => (sMk m ((Classical.choose hp).1 + δ', r₁ * (Classical.choose hp).2.1,
          r₂ * (Classical.choose hp).2.2), p.2)) (fun _ => p)
    have hf_eq : ∀ (p : Mf m) (x : ℝ × ℝ × ℝ),
        c < x.1 → x.1 < d → (x.2.1, x.2.2) ∈ B → sMk m x = p.1 →
        f p = (sMk m (x.1 + δ', r₁ * x.2.1, r₂ * x.2.2), p.2) := by
      intro p x hx1 hx2 hxB hxp; have hp : p ∈ W := ⟨x, ⟨hx1, hx2, hxB⟩, hxp⟩
      have hfp : f p = (sMk m ((Classical.choose hp).1 + δ', r₁ * (Classical.choose hp).2.1,
          r₂ * (Classical.choose hp).2.2), p.2) := dif_pos hp
      have hspec := Classical.choose_spec hp
      have heq := slabPatch_inj m hlen_cd hB_sm hspec.1 ⟨hx1, hx2, hxB⟩ (hspec.2.trans hxp.symm)
      rw [hfp, heq]
    have hf_isom : ∀ q ∈ W, ContMDiffAt I6 I6 1 f q ∧ ∀ u : TangentSpace I6 q, rNm (gBs m) (f q)
            (mfderiv I6 I6 f q u) =
          rNm (gBs m) q u := by
      intro q ⟨x, ⟨hx1, hx2, hxB⟩, hxq⟩
      have hloc : ∀ᶠ r in nhds q, ∀ y : ℝ × ℝ × ℝ, y ∈ sBl x (1 / 4) → sMk m y = r.1 →
          f r = (sMk m (y.1 + δ', r₁ * y.2.1 + 0, r₂ * y.2.2 + 0), r.2) := by
        rcases Metric.isOpen_iff.mp hB_open (x.2.1, x.2.2) hxB with ⟨εB, hεB, hεB_sub⟩
        let rad : ℝ := min (1 / 4) (min (min (x.1 - c) (d - x.1)) (εB / 2))
        have hrad : 0 < rad := lt_min (by norm_num)
          (lt_min (lt_min (sub_pos.mpr hx1) (sub_pos.mpr hx2)) (half_pos hεB))
        have hopen : IsOpen { r : Mf m | r.1 ∈ sMk m '' sBl x rad } :=
          ((oqm_s m).isOpenMap _ (isOpen_solBall x rad)).preimage continuous_fst
        filter_upwards [hopen.mem_nhds ⟨x, mem_solBall_self x hrad, hxq⟩] with r ⟨y₀, hy₀, hy₀r⟩
          y hy hyr
        have hrad4 : rad ≤ 1 / 4 := min_le_left _ _
        have hy₀_half : y₀ ∈ sBl x (1 / 2) :=
          ⟨hy₀.1.trans_le (hrad4.trans (by norm_num)), hy₀.2.trans_le (by nlinarith)⟩
        have hy_half : y ∈ sBl x (1 / 2) := ⟨hy.1.trans (by norm_num), hy.2.trans (by norm_num)⟩
        have hyeq : y = y₀ := s_inj m x hy_half hy₀_half (hyr.trans hy₀r.symm); subst hyeq
        have hrad_th : rad ≤ min (x.1 - c) (d - x.1) := (min_le_right _ _).trans (min_le_left _ _)
        have hrad_B : rad ≤ εB / 2 := (min_le_right _ _).trans (min_le_right _ _)
        rcases abs_lt.mp (hy₀.1.trans_le hrad_th) with ⟨ht1, ht2⟩
        have hyB : (y.2.1, y.2.2) ∈ B := by
          apply hεB_sub
          rw [mem_ball, Prod.dist_eq, max_lt_iff]
          have hsq1 : (y.2.1 - x.2.1) ^ 2 < εB ^ 2 :=
            by nlinarith [hy₀.2, sq_nonneg (y.2.2 - x.2.2)]
          have hsq2 : (y.2.2 - x.2.2) ^ 2 < εB ^ 2 :=
            by nlinarith [hy₀.2, sq_nonneg (y.2.1 - x.2.1)]
          exact ⟨by rw [Real.dist_eq]; nlinarith [sq_abs (y.2.1 - x.2.1),
            abs_nonneg (y.2.1 - x.2.1)],
                 by rw [Real.dist_eq]; nlinarith [sq_abs (y.2.2 - x.2.2),
                   abs_nonneg (y.2.2 - x.2.2)]⟩
        simpa only [add_zero] using hf_eq r y (by linarith [min_le_left (x.1 - c) (d - x.1)])
          (by linarith [min_le_right (x.1 - c) (d - x.1)]) hyB hyr
      exact gBs_aff m δ' (0, 0) hxq hloc
    let κ : ℝ := exp (-lam m); have hκ : 0 < κ := exp_pos _
    rcases measurableSet_slabPatch m hcd hlen_cd hB_open hB_sm Set.Subset.rfl
      (measurableSet_Ioo.prod measurableSet_Ioo) with ⟨_, coord, _, hcoord_eq, _⟩
    have hcoord_lip : (∀ q ∈ W, ContMDiffAt I6 I1 1 (fun r => (coord r).1) q ∧
          ∀ u, κ * (@abs ℝ _ _ (mfderiv I6 I1 (fun r => (coord r).1) q u)) ≤ rNm (gBs m) q u) ∧
        (∀ q ∈ W, ContMDiffAt I6 I1 1 (fun r => (coord r).2) q ∧
          ∀ u, κ * (@abs ℝ _ _ (mfderiv I6 I1 (fun r => (coord r).2) q u)) ≤ rNm (gBs m) q u) := by
      have hboth : ∀ (idx : Fin 2) (q : Mf m), q ∈ W → ContMDiffAt I6 I1 1
            (fun r => if idx = 0 then (coord r).1 else (coord r).2) q ∧
          ∀ u, κ * (@abs ℝ _ _ (mfderiv I6 I1 (fun r => if idx =
            0 then (coord r).1 else (coord r).2) q u)) ≤
            rNm (gBs m) q u := by
        intro idx q ⟨x, ⟨hx1, hx2, hxB⟩, hxq⟩; let eq := chartAt (Model 6) q
        rcases chart_mem_atlas (Model 6) q with ⟨bq, sq', hbq⟩
        have hq_sol : sMk m (uSl (eq q)) = q.1 := by
          simpa only [eq, hbq, mCs] using congrArg Prod.fst (eq.left_inv (mem_chart_source _ q))
        rcases Quotient.exact (s := sRl m) (hq_sol.trans hxq.symm) with ⟨g0, hact⟩
        let a_s : ℝ := if idx = 0 then exp ((g0.1 : ℝ) * lam m) else exp (-((g0.1 : ℝ) * lam m))
        let b_s : ℝ := if idx = 0 then (lVc m g0.2.1 g0.2.2).1 else (lVc m g0.2.1 g0.2.2).2
        let fi : Fin 6 := if idx = 0 then 1 else 2
        have hev : (fun r => if idx = 0 then (coord r).1 else (coord r).2) =ᶠ[nhds q]
            fun r => a_s * eq r fi + b_s := by
          have hcont_act : Continuous (solAct m g0) := by unfold solAct; fun_prop
          have hopen_act : IsOpen ((solAct m g0) ⁻¹'
              { y : ℝ × ℝ × ℝ | c < y.1 ∧ y.1 < d ∧ (y.2.1, y.2.2) ∈ B }) :=
            ((isOpen_lt continuous_const continuous_fst).inter
              ((isOpen_lt continuous_fst continuous_const).inter
                (hB_open.preimage continuous_snd))).preimage hcont_act
          have hu_cont : Continuous (uSl : Model 6 → ℝ × ℝ × ℝ) := ((epr 0).continuous).prodMk
              (((epr 1).continuous).prodMk ((epr 2).continuous))
          have hq_in : solAct m g0 (uSl (eq q)) ∈
              { y : ℝ × ℝ × ℝ | c < y.1 ∧ y.1 < d ∧ (y.2.1, y.2.2) ∈ B } := by
            rw [hact]; exact ⟨hx1, hx2, hxB⟩
          filter_upwards [(eq.continuousOn.isOpen_inter_preimage eq.open_source
            (hopen_act.preimage hu_cont)).mem_nhds ⟨mem_chart_source _ q, hq_in⟩] with r ⟨hrs, hrb⟩
          have hr0 : sMk m (uSl (eq r)) = r.1 := by
            have h := congrArg Prod.fst (eq.left_inv hrs); simpa only [eq, hbq, mCs] using h
          have hr_sol : sMk m (solAct m g0 (uSl (eq r))) = r.1 :=
            (Quotient.sound (s := sRl m) ⟨g0, rfl⟩).symm.trans hr0
          have hceq := hcoord_eq r hrb.1 hrb.2.1 hrb.2.2 hr_sol
          fin_cases idx <;> simp [hceq, solAct, uSl, a_s, b_s, fi]
        let L : Model 6 →L[ℝ] ℝ := a_s • (epr fi)
        have hsub : HasFDerivAt (fun z : Model 6 => a_s * z fi + b_s) L (eq q) :=
          (((epr fi).hasFDerivAt (x := eq q)).const_mul a_s).add_const b_s
        refine ⟨?_, fun u => ?_⟩
        · exact (((((epr fi).contDiff (n :=
          1)).const_smul a_s).add contDiff_const).contMDiff.contMDiffAt.comp q
            (((contMDiffOn_chart (I := I6) (n := ↑(⊤ : ℕ∞)) (x := q)).contMDiffAt
              (chart_source_mem_nhds _ q)).of_le (WithTop.coe_le_coe.mpr
                le_top))).congr_of_eventuallyEq hev
        · have hde : MDifferentiableAt I6
              I6 eq q :=
            ((contMDiffOn_chart (I := I6) (n := ↑(⊤ : ℕ∞)) (x := q)).contMDiffAt
              (chart_source_mem_nhds _ q)).mdifferentiableAt (by simp)
          set w' : Model 6 := mfderiv I6 I6 eq q u
          have hmf : (mfderiv I6 I1
              (fun r => if idx = 0 then (coord r).1 else (coord r).2) q u : ℝ) = a_s * w' fi := by
            rw [hev.mfderiv_eq]
            have hmc := congrArg (fun M => (show ℝ from M u))
              (mfderiv_comp q hsub.differentiableAt.mdifferentiableAt hde)
            refine hmc.trans ?_
            change (show ℝ from mfderiv I6 I1 (fun z : Model 6 => a_s * z fi + b_s) (eq q) w') =
              a_s * w' fi
            rw [mfderiv_eq_fderiv, hsub.fderiv]
            rfl
          rw [hmf, show rNm (gBs m) q u = _ from
            rNm_ch m (fun _ => 1) contDiff_const (fun _ => rfl)
              (fun _ => one_pos) q q (mem_chart_source _ q) u, one_mul,
            ← sqrt_sq (mul_nonneg hκ.le (abs_nonneg (a_s * w' fi)))]
          refine sqrt_le_sqrt ?_
          have hx1_eq : x.1 = eq q 0 + (g0.1 : ℝ) := (congrArg Prod.fst hact).symm
          have hx1_01 : 0 < x.1 ∧ x.1 < 1 := ⟨lt_of_le_of_lt hc0 hx1, lt_of_lt_of_le hx2 hd1⟩
          have hterm_le : w' fi ^ 2 * dBs m (eq q) fi ≤ ∑ i : Fin 6, w' i ^ 2 * dBs m (eq q) i :=
            Finset.single_le_sum (fun i _ => mul_nonneg (sq_nonneg _) (dBp m _ i).le) (mem_univ fi)
          refine le_trans ?_ hterm_le
          rw [mul_pow, sq_abs, mul_pow]
          have hcoeff : κ ^ 2 * a_s ^ 2 ≤ dBs m (eq q) fi := by
            have hl0 := lam_nonneg m
            have hu1 : (eq q 0 + (g0.1 : ℝ)) * lam m ≤ 1 * lam m :=
              mul_le_mul_of_nonneg_right (hx1_eq ▸ hx1_01.2.le) hl0
            have hu0 : 0 ≤ (eq q 0 + (g0.1 : ℝ)) * lam m := mul_nonneg (hx1_eq ▸ hx1_01.1.le) hl0
            fin_cases idx
            · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, κ, a_s, fi, dBs,
                ← exp_nat_mul, ← exp_add]
              exact exp_le_exp.mpr (by push_cast; linarith)
            · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, κ, a_s, fi, dBs,
                ← exp_nat_mul, ← exp_add]
              exact exp_le_exp.mpr (by push_cast; linarith)
          calc κ ^ 2 * (a_s ^ 2 * w' fi ^ 2) = w' fi ^ 2 * (κ ^ 2 * a_s ^ 2) := by ring
            _ ≤ w' fi ^ 2 * dBs m (eq q) fi := mul_le_mul_of_nonneg_left hcoeff (sq_nonneg _)
      exact ⟨fun q hq => by simpa using hboth 0 q hq, fun q hq => by simpa using hboth 1 q hq⟩
    have hsub_eps : ∀ (ε : ℝ), 0 < ε → ε < min ((d - c) / 3) (min (l₁ / 3) (l₂ / 3)) → rHs (gBs m)
          (sPt m (c + ε + δ') (d - ε + δ')
            (Set.Ioo (r₁ * ε) (r₁ * (l₁ - ε)) ×ˢ Set.Ioo (r₂ * ε) (r₂ * (l₂ - ε)))) ≤
        rHs (gBs m)
          (sPt m (c + ε) (d - ε) (Set.Ioo ε (l₁ - ε) ×ˢ Set.Ioo ε (l₂ - ε))) := by
      intro ε hε hε_lt; have hε_cd : ε < (d - c) / 3 := hε_lt.trans_le (min_le_left _ _)
      have hε_l1 : ε < l₁ / 3 := hε_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hε_l2 : ε < l₂ / 3 := hε_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      let Uε := sPt m (c + ε) (d - ε) (Set.Ioo ε (l₁ - ε) ×ˢ Set.Ioo ε (l₂ - ε))
      have himg : f '' Uε = sPt m (c + ε + δ') (d - ε + δ')
          (Set.Ioo (r₁ * ε) (r₁ * (l₁ - ε)) ×ˢ Set.Ioo (r₂ * ε) (r₂ * (l₂ - ε))) := by
        have hr1 : 0 < r₁ := exp_pos _; have hr2 : 0 < r₂ := exp_pos _; ext p; constructor
        · rintro ⟨q, ⟨x, ⟨hx1, hx2, hxB1, hxB2⟩, hxq⟩, rfl⟩
          rw [hf_eq q x (by linarith) (by linarith)
            ⟨⟨by linarith [hxB1.1], by linarith [hxB1.2]⟩,
             ⟨by linarith [hxB2.1], by linarith [hxB2.2]⟩⟩ hxq]
          exact ⟨(x.1 + δ', r₁ * x.2.1, r₂ * x.2.2),
            ⟨by linarith, by linarith,
             ⟨mul_lt_mul_of_pos_left hxB1.1 hr1, mul_lt_mul_of_pos_left hxB1.2 hr1⟩,
             ⟨mul_lt_mul_of_pos_left hxB2.1 hr2, mul_lt_mul_of_pos_left hxB2.2 hr2⟩⟩, rfl⟩
        · rintro ⟨y, ⟨hy1, hy2, hyB1, hyB2⟩, hyp⟩
          let x : ℝ × ℝ × ℝ := (y.1 - δ', r₁⁻¹ * y.2.1, r₂⁻¹ * y.2.2)
          have hxB1 : ε < x.2.1 ∧ x.2.1 < l₁ - ε :=
            ⟨(lt_inv_mul_iff₀ hr1).mpr hyB1.1, (inv_mul_lt_iff₀ hr1).mpr hyB1.2⟩
          have hxB2 : ε < x.2.2 ∧ x.2.2 < l₂ - ε :=
            ⟨(lt_inv_mul_iff₀ hr2).mpr hyB2.1, (inv_mul_lt_iff₀ hr2).mpr hyB2.2⟩
          refine ⟨(sMk m x, p.2), ⟨x, ⟨by change c + ε < y.1 - δ'; linarith,
            by change y.1 - δ' < d - ε; linarith, hxB1, hxB2⟩, rfl⟩, ?_⟩
          rw [hf_eq (sMk m x, p.2) x (by change c < y.1 - δ'; linarith)
            (by change y.1 - δ' < d; linarith)
            ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩ rfl]
          have hxy : (x.1 + δ', r₁ * x.2.1, r₂ * x.2.2) = y := by
            simp only [x, sub_add_cancel, mul_inv_cancel_left₀ hr1.ne',
              mul_inv_cancel_left₀ hr2.ne']
          exact Prod.ext (hxy.symm ▸ hyp) rfl
      let η : ℝ := min 1 κ * ε; have hη : 0 < η := mul_pos (lt_min one_pos hκ) hε
      have h := map_rHs (gBs m) (gBs m) f Uε
        (η := ofR (η / 2)) (ENNReal.ofReal_pos.mpr (half_pos hη)) one_pos
        (fun p hp q _ hpq => by
          have hlt : riemDist (gBs m) p q < ofR η :=
            hpq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη))
          dsimp only [ofR]; rw [ENNReal.ofReal_one, one_mul]
          refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
          rcases exists_path_of_riemDist_lt (gBs m) (lt_min hlt hr) with
            ⟨γ, h0, h1, hγ, hlen⟩
          have hplen : rPL (gBs m) γ 0 1 < ofR η := hlen.trans_le (min_le_left (ofR η) r)
          have htop : rPL (gBs m) γ 0 1 ≠ ⊤ := hplen.ne_top
          let L := (rPL (gBs m) γ 0 1).toReal
          have hL_lt : L < η := (ENNReal.ofReal_lt_ofReal_iff hη).mp
            (by rwa [ENNReal.ofReal_toReal htop])
          have hL_eps : L < ε := hL_lt.trans_le (mul_le_of_le_one_left hε.le (min_le_left 1 κ))
          have hL_keps : L / κ < ε := by
            rw [div_lt_iff₀ hκ, mul_comm]
            exact hL_lt.trans_le (mul_le_mul_of_nonneg_right (min_le_right 1 κ) hε.le)
          let η₁ := max L (L / κ); have hη₁_lt : η₁ < ε := max_lt hL_eps hL_keps
          let Kbox : Set (ℝ × ℝ × ℝ) := Set.Icc (c + ε - η₁) (d - ε + η₁) ×ˢ
              (Set.Icc (ε - η₁) (l₁ - ε + η₁) ×ˢ Set.Icc (ε - η₁) (l₂ - ε + η₁))
          let Kc : Set (Mf m) := { z | z.1 ∈ sMk m '' Kbox }
          have hKc_closed : IsClosed Kc :=
            (((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
              (oqm_s m).continuous).isClosed).preimage continuous_fst
          have hKc_W : Kc ⊆ W := by
            rintro z ⟨x, ⟨hx1, hx2, hx3⟩, hxz⟩
            exact ⟨x, ⟨by linarith [hx1.1], by linarith [hx1.2],
              ⟨by linarith [hx2.1], by linarith [hx2.2]⟩,
              ⟨by linarith [hx3.1], by linarith [hx3.2]⟩⟩, hxz⟩
          rcases h0.symm ▸ hp with ⟨x₀, ⟨hx₀1, hx₀2, hx₀B1, hx₀B2⟩, hx₀p⟩
          have h0W : γ 0 ∈ W := ⟨x₀, ⟨by linarith, by linarith,
            ⟨by linarith [hx₀B1.1], by linarith [hx₀B1.2]⟩,
            ⟨by linarith [hx₀B2.1], by linarith [hx₀B2.2]⟩⟩, hx₀p⟩
          rcases sTh_lip m hlen_cd (fun _ => 1) contDiff_const (fun _ => rfl)
            (fun _ => one_pos) one_pos (fun _ _ => by norm_num) with ⟨hth_d, hth_l⟩
          have hstay : ∀ τ ∈ Set.Icc (0 : ℝ) 1, γ τ ∈ W :=
            path_stays_of_closed_trap hW_open hKc_closed hKc_W hγ.continuous h0W
              fun τ hτ hs => by
                have hW_sl : ∀ u ∈ Set.Icc 0 τ, γ u ∈ slb m c d := fun u hu => by
                  rcases hs u hu with ⟨x, ⟨h1', h2', _⟩, hxp⟩; exact ⟨x, ⟨h1', h2'⟩, hxp⟩
                have hb0 := path_le (gBs m) one_pos hth_d hth_l hγ hτ.1 hτ.2 hW_sl htop
                have hb1 := path_le (gBs m) hκ
                  (fun z hz => (hcoord_lip.1 z hz).1) (fun z hz => (hcoord_lip.1 z hz).2)
                  hγ hτ.1 hτ.2 hs htop
                have hb2 := path_le (gBs m) hκ
                  (fun z hz => (hcoord_lip.2 z hz).1) (fun z hz => (hcoord_lip.2 z hz).2)
                  hγ hτ.1 hτ.2 hs htop
                rcases hs τ ⟨hτ.1, le_rfl⟩ with ⟨xt, ⟨hxt1, hxt2, hxtB⟩, hxtg⟩
                have ht0 : sTh m c d (γ 0) = x₀.1 :=
                  slabTheta_eq m hlen_cd ⟨by linarith, by linarith⟩ hx₀p
                have htt : sTh m c d (γ τ) = xt.1 := slabTheta_eq m hlen_cd ⟨hxt1, hxt2⟩ hxtg
                have hc0' : coord (γ 0) = (x₀.2.1, x₀.2.2) :=
                  hcoord_eq (γ 0) (by linarith) (by linarith)
                    ⟨⟨by linarith [hx₀B1.1], by linarith [hx₀B1.2]⟩,
                     ⟨by linarith [hx₀B2.1], by linarith [hx₀B2.2]⟩⟩ hx₀p
                have hct' : coord (γ τ) = (xt.2.1, xt.2.2) := hcoord_eq (γ τ) hxt1 hxt2 hxtB hxtg
                rw [one_mul, htt, ht0] at hb0; rw [hct', hc0'] at hb1 hb2
                have hd0 : |xt.1 - x₀.1| ≤ η₁ := hb0.trans (le_max_left L (L / κ))
                have hd1 : |xt.2.1 - x₀.2.1| ≤ η₁ :=
                  ((le_div_iff₀ hκ).mpr (by linarith)).trans (le_max_right L (L / κ))
                have hd2 : |xt.2.2 - x₀.2.2| ≤ η₁ :=
                  ((le_div_iff₀ hκ).mpr (by linarith)).trans (le_max_right L (L / κ))
                have hx₀B1a := hx₀B1.1; have hx₀B1b := hx₀B1.2
                have hx₀B2a := hx₀B2.1; have hx₀B2b := hx₀B2.2
                exact ⟨xt, ⟨⟨by linarith [(abs_le.mp hd0).1], by linarith [(abs_le.mp hd0).2]⟩,
                  ⟨by linarith [(abs_le.mp hd1).1], by linarith [(abs_le.mp hd1).2]⟩,
                  ⟨by linarith [(abs_le.mp hd2).1], by linarith [(abs_le.mp hd2).2]⟩⟩, hxtg⟩
          have hfγ : ContMDiffOn I1 I6 1 (f ∘ γ) (Set.Icc 0 1) := fun τ hτ =>
            ((hf_isom (γ τ) (hstay τ hτ)).1.comp τ hγ.contMDiffAt).contMDiffWithinAt
          have hplen_eq : rPL (gBs m) (f ∘ γ) 0 1 =
              rPL (gBs m) γ 0 1 := by
            rw [riemPathLen_eq_lintegral, riemPathLen_eq_lintegral]
            refine setLIntegral_congr_fun measurableSet_Icc fun τ hτ => ?_
            congr 1
            have hmc := congrArg (fun L => L (1 : ℝ))
              (mfderiv_comp τ ((hf_isom (γ τ) (hstay τ hτ)).1.mdifferentiableAt one_ne_zero)
                (hγ.contMDiffAt.mdifferentiableAt one_ne_zero))
            exact (congrArg (rNm (gBs m) (f (γ τ))) hmc).trans ((hf_isom (γ τ) (hstay τ hτ)).2 _)
          calc riemDist (gBs m) (f p) (f q)
              ≤ rPL (gBs m) (f ∘ γ) 0 1 :=
                riemDist_le_pathLen (gBs m) hfγ (congrArg f h0) (congrArg f h1) zero_le_one
            _ = rPL (gBs m) γ 0 1 := hplen_eq
            _ ≤ r := hlen.le.trans (min_le_right _ _))
      simpa only [himg, one_pow, ENNReal.ofReal_one, one_mul] using h
    let m₀ : ℝ := min ((d - c) / 3) (min (l₁ / 3) (l₂ / 3))
    have hm₀ : 0 < m₀ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    let εs : ℕ → ℝ := fun n => m₀ / ((n : ℝ) + 2)
    have hεs_pos : ∀ n, 0 < εs n := fun n =>
      div_pos hm₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hεs_lt : ∀ n, εs n < m₀ := fun n =>
      div_lt_self hm₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hεs_anti : Antitone εs := fun i j hij =>
      div_le_div_of_nonneg_left hm₀.le (by linarith [Nat.cast_nonneg (α := ℝ) i])
        (by linarith [show (i : ℝ) ≤ (j : ℝ) by exact_mod_cast hij])
    let S1 : ℕ → Set (Mf m) := fun n =>
      sPt m (c + εs n) (d - εs n) (Set.Ioo (εs n) (l₁ - εs n) ×ˢ Set.Ioo (εs n) (l₂ - εs n))
    let S2 : ℕ → Set (Mf m) := fun n =>
      sPt m (c + εs n + δ') (d - εs n + δ')
        (Set.Ioo (r₁ * εs n) (r₁ * (l₁ - εs n)) ×ˢ Set.Ioo (r₂ * εs n) (r₂ * (l₂ - εs n)))
    have hr1 : 0 < r₁ := exp_pos _; have hr2 : 0 < r₂ := exp_pos _
    have hmono1 : Monotone S1 := fun i j hij p ⟨x, ⟨h1, h2, h3, h4⟩, hxp⟩ => by
      have he := hεs_anti hij
      exact ⟨x, ⟨by linarith, by linarith,
        ⟨by linarith [h3.1], by linarith [h3.2]⟩,
        ⟨by linarith [h4.1], by linarith [h4.2]⟩⟩, hxp⟩
    have hmono2 : Monotone S2 := fun i j hij p ⟨x, ⟨h1, h2, h3, h4⟩, hxp⟩ => by
      have he := hεs_anti hij
      exact ⟨x, ⟨by linarith, by linarith,
        ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_left he hr1.le) h3.1,
         lt_of_lt_of_le h3.2 (mul_le_mul_of_nonneg_left (by linarith) hr1.le)⟩,
        ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_left he hr2.le) h4.1,
         lt_of_lt_of_le h4.2 (mul_le_mul_of_nonneg_left (by linarith) hr2.le)⟩⟩, hxp⟩
    have hunion1 : (⋃ n, S1 n) = W := by
      ext p; constructor
      · rintro ⟨_, ⟨n, rfl⟩, x, ⟨h1, h2, h3, h4⟩, hxp⟩; have he := hεs_pos n
        exact ⟨x, ⟨by linarith, by linarith,
          ⟨by linarith [h3.1], by linarith [h3.2]⟩,
          ⟨by linarith [h4.1], by linarith [h4.2]⟩⟩, hxp⟩
      · rintro ⟨x, ⟨h1, h2, h3, h4⟩, hxp⟩
        let g1 := min (min (x.1 - c) (d - x.1))
          (min (min x.2.1 (l₁ - x.2.1)) (min x.2.2 (l₂ - x.2.2)))
        have hg1 : 0 < g1 := lt_min (lt_min (sub_pos.mpr h1) (sub_pos.mpr h2))
          (lt_min (lt_min h3.1 (sub_pos.mpr h3.2)) (lt_min h4.1 (sub_pos.mpr h4.2)))
        rcases exists_nat_gt (m₀ / g1) with ⟨n, hn⟩
        have hlt : εs n < g1 := by
          change m₀ / ((n : ℝ) + 2) < g1
          rw [div_lt_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])]
          have := (div_lt_iff₀ hg1).mp hn; nlinarith
        have ha1 : εs n < min (x.1 - c) (d - x.1) := hlt.trans_le (min_le_left _ _)
        have ha2 : εs n < min x.2.1 (l₁ - x.2.1) :=
          hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have ha3 : εs n < min x.2.2 (l₂ - x.2.2) :=
          hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        exact Set.mem_iUnion.mpr ⟨n, x,
          ⟨by linarith [min_le_left (x.1 - c) (d - x.1)],
           by linarith [min_le_right (x.1 - c) (d - x.1)],
           ⟨lt_of_lt_of_le ha2 (min_le_left _ _), by linarith [min_le_right x.2.1 (l₁ - x.2.1)]⟩,
           ⟨lt_of_lt_of_le ha3 (min_le_left _ _), by linarith [min_le_right x.2.2 (l₂ - x.2.2)]⟩⟩,
          hxp⟩
    have hunion2 : (⋃ n, S2 n) =
        sPt m (c + δ') (d + δ') (Set.Ioo 0 (r₁ * l₁) ×ˢ Set.Ioo 0 (r₂ * l₂)) := by
      ext p; constructor
      · rintro ⟨_, ⟨n, rfl⟩, x, ⟨h1, h2, h3, h4⟩, hxp⟩; have he := hεs_pos n
        exact ⟨x, ⟨by linarith, by linarith, ⟨(mul_pos hr1 he).trans h3.1,
           h3.2.trans (mul_lt_mul_of_pos_left (by linarith) hr1)⟩,
          ⟨(mul_pos hr2 he).trans h4.1,
           h4.2.trans (mul_lt_mul_of_pos_left (by linarith) hr2)⟩⟩, hxp⟩
      · rintro ⟨x, ⟨h1, h2, h3, h4⟩, hxp⟩
        let g1 := min (min (x.1 - (c + δ')) (d + δ' - x.1))
          (min (min (x.2.1 / r₁) (l₁ - x.2.1 / r₁)) (min (x.2.2 / r₂) (l₂ - x.2.2 / r₂)))
        have hx1l : x.2.1 / r₁ < l₁ := by rw [div_lt_iff₀ hr1, mul_comm]; exact h3.2
        have hx2l : x.2.2 / r₂ < l₂ := by rw [div_lt_iff₀ hr2, mul_comm]; exact h4.2
        have hg1 : 0 < g1 := lt_min (lt_min (sub_pos.mpr h1) (sub_pos.mpr h2))
          (lt_min (lt_min (div_pos h3.1 hr1) (sub_pos.mpr hx1l))
            (lt_min (div_pos h4.1 hr2) (sub_pos.mpr hx2l)))
        rcases exists_nat_gt (m₀ / g1) with ⟨n, hn⟩
        have hlt : εs n < g1 := by
          change m₀ / ((n : ℝ) + 2) < g1
          rw [div_lt_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])]
          have := (div_lt_iff₀ hg1).mp hn; nlinarith
        have ha1 : εs n < min (x.1 - (c + δ')) (d + δ' - x.1) := hlt.trans_le (min_le_left _ _)
        have ha2 : εs n < min (x.2.1 / r₁) (l₁ - x.2.1 / r₁) :=
          hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have ha3 : εs n < min (x.2.2 / r₂) (l₂ - x.2.2 / r₂) :=
          hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have hb2a : r₁ * εs n < x.2.1 := by
          rw [mul_comm, ← lt_div_iff₀ hr1]; exact ha2.trans_le (min_le_left _ _)
        have hb2b : x.2.1 < r₁ * (l₁ - εs n) := by
          rw [mul_comm, ← div_lt_iff₀ hr1]; linarith [ha2.trans_le (min_le_right _ _)]
        have hb3a : r₂ * εs n < x.2.2 := by
          rw [mul_comm, ← lt_div_iff₀ hr2]; exact ha3.trans_le (min_le_left _ _)
        have hb3b : x.2.2 < r₂ * (l₂ - εs n) := by
          rw [mul_comm, ← div_lt_iff₀ hr2]; linarith [ha3.trans_le (min_le_right _ _)]
        exact Set.mem_iUnion.mpr ⟨n, x,
          ⟨by linarith [min_le_left (x.1 - (c + δ')) (d + δ' - x.1)],
           by linarith [min_le_right (x.1 - (c + δ')) (d + δ' - x.1)],
           ⟨hb2a, hb2b⟩, ⟨hb3a, hb3b⟩⟩, hxp⟩
    have ht1 : Tendsto (fun n => rHs (gBs m) (S1 n)) atTop
        (nhds (rHs (gBs m) W)) := by
      rw [← hunion1]; exact MeasureTheory.tendsto_measure_iUnion_atTop hmono1
    have ht2 : Tendsto (fun n => rHs (gBs m) (S2 n)) atTop (nhds (rHs (gBs m)
          (sPt m (c + δ') (d + δ') (Set.Ioo 0 (r₁ * l₁) ×ˢ Set.Ioo 0 (r₂ * l₂))))) := by
      rw [← hunion2]; exact MeasureTheory.tendsto_measure_iUnion_atTop hmono2
    exact le_of_tendsto_of_tendsto ht2 ht1
      (Eventually.of_forall fun n => hsub_eps (εs n) (hεs_pos n) (hεs_lt n))
private lemma riemHaus_base_slabPatch_scale_box (m : ℕ) {a b δ h : ℝ} (ha0 : 0 ≤ a)
    (hab : a < b) (hb1 : b ≤ 1) (hδ0 : 0 ≤ δ) (hbδ : b + δ ≤ 1) (hh : 0 < h)
    (hsh : exp (δ * lam m) * h ≤ 1 / 4) :
    let s := exp (δ * lam m)
    rHs (gBs m) (sPt m a b (Set.Ioo 0 h ×ˢ Set.Ioo 0 (s * h))) = rHs (gBs m)
        (sPt m (a + δ) (b + δ) (Set.Ioo 0 (s * h) ×ˢ Set.Ioo 0 h)) := by
  intro s; have hs_pos : 0 < s := exp_pos _
  have hs_ge1 : 1 ≤ s := Real.one_le_exp (mul_nonneg hδ0 (lam_nonneg m))
  have hh_le : h ≤ s * h := le_mul_of_one_le_left hh.le hs_ge1
  have hsm_box : ∀ {u₁ u₂ : ℝ}, u₁ ≤ 1 / 4 → u₂ ≤ 1 / 4 →
      smallEuclid (Set.Ioo 0 u₁ ×ˢ Set.Ioo 0 u₂) := by
    intro u₁ u₂ hu₁ hu₂ p hp q hq
    have h1 : |p.1 - q.1| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hp.1.1, hq.1.2],
      by linarith [hp.1.2, hq.1.1]⟩
    have h2 : |p.2 - q.2| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hp.2.1, hq.2.2],
      by linarith [hp.2.2, hq.2.1]⟩
    nlinarith [sq_abs (p.1 - q.1), sq_abs (p.2 - q.2), abs_nonneg (p.1 - q.1),
      abs_nonneg (p.2 - q.2)]
  have hcancel1 : exp (-(δ * lam m)) * (s * h) = h := by
    simp only [s, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  have hcancel2 : exp ((-δ) * lam m) * (s * h) = h := by rw [neg_mul]; exact hcancel1
  have hcancel3 : exp (-((-δ) * lam m)) * h = s * h := by rw [neg_mul, neg_neg]
  have h1 := rHs_scale m ha0 hab hb1 (by linarith) hbδ
    hh (mul_pos hs_pos hh) (hsm_box (hh_le.trans hsh) hsh)
  rw [hcancel1] at h1
  have h2 := rHs_scale m (c := a + δ) (d := b + δ) (δ' := -δ)
    (by linarith) (by linarith) hbδ (by linarith) (by linarith)
    (mul_pos hs_pos hh) hh (hsm_box hsh (hh_le.trans hsh))
  simp only [hcancel2, hcancel3, add_neg_cancel_right] at h2; exact le_antisymm h2 h1
private lemma rHs_slab (m : ℕ) {a b δ : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hb1 : b ≤ 1) (haδ : 0 ≤ a + δ) (hbδ : b + δ ≤ 1) :
    rHs (gBs m) (slb m a b) = rHs (gBs m) (slb m (a + δ) (b + δ)) := by
  have hpos_delta : ∀ {a₀ b₀ d₀ : ℝ}, 0 ≤ a₀ → a₀ < b₀ → b₀ ≤ 1 → 0 ≤ d₀ → b₀ + d₀ ≤ 1 →
      rHs (gBs m) (slb m a₀ b₀) =
        rHs (gBs m) (slb m (a₀ + d₀) (b₀ + d₀)) := by
    intro a₀ b₀ d₀ ha₀ hab₀ hb₀ hd₀ hbd₀
    let tile : ℤ × ℤ → Set (ℝ × ℝ) := fun ij =>
      Set.Ico ((ij.1 : ℝ) / 4) (((ij.1 : ℝ) + 1) / 4) ×ˢ
        Set.Ico ((ij.2 : ℝ) / 4) (((ij.2 : ℝ) + 1) / 4)
    let otile : ℤ × ℤ → Set (ℝ × ℝ) := fun ij =>
      Set.Ioo ((ij.1 : ℝ) / 4 - 1 / 16) (((ij.1 : ℝ) + 1) / 4 + 1 / 16) ×ˢ
        Set.Ioo ((ij.2 : ℝ) / 4 - 1 / 16) (((ij.2 : ℝ) + 1) / 4 + 1 / 16)
    have htile_sub : ∀ ij, tile ij ⊆ otile ij := fun ij u ⟨h1, h2⟩ =>
      ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
    have htile_meas : ∀ ij, MeasurableSet (tile ij) := fun _ =>
      measurableSet_Ico.prod measurableSet_Ico
    have hotile_open : ∀ ij, IsOpen (otile ij) := fun _ => isOpen_Ioo.prod isOpen_Ioo
    have hotile_sm : ∀ ij, smallEuclid (otile ij) := fun ij u ⟨hu1, hu2⟩ v ⟨hv1, hv2⟩ => by
      have h1 : |u.1 - v.1| ≤ 3 / 8 :=
        abs_le.mpr ⟨by linarith [hu1.1, hv1.2], by linarith [hu1.2, hv1.1]⟩
      have h2 : |u.2 - v.2| ≤ 3 / 8 :=
        abs_le.mpr ⟨by linarith [hu2.1, hv2.2], by linarith [hu2.2, hv2.1]⟩
      nlinarith [sq_abs (u.1 - v.1), sq_abs (u.2 - v.2), abs_nonneg (u.1 - v.1),
        abs_nonneg (u.2 - v.2)]
    have htile_disj : Pairwise (Function.onFun Disjoint tile) := by
      intro ij kl hne; refine Set.disjoint_left.mpr fun u hu hk => hne ?_
      have hi : ij.1 = kl.1 := by
        have h1 : (ij.1 : ℝ) < (kl.1 : ℝ) + 1 := by linarith [hu.1.1, hk.1.2]
        have h2 : (kl.1 : ℝ) < (ij.1 : ℝ) + 1 := by linarith [hk.1.1, hu.1.2]
        have z1 : ij.1 < kl.1 + 1 := by exact_mod_cast h1
        have z2 : kl.1 < ij.1 + 1 := by exact_mod_cast h2
        omega
      have hj : ij.2 = kl.2 := by
        have h1 : (ij.2 : ℝ) < (kl.2 : ℝ) + 1 := by linarith [hu.2.1, hk.2.2]
        have h2 : (kl.2 : ℝ) < (ij.2 : ℝ) + 1 := by linarith [hk.2.1, hu.2.2]
        have z1 : ij.2 < kl.2 + 1 := by exact_mod_cast h1
        have z2 : kl.2 < ij.2 + 1 := by exact_mod_cast h2
        omega
      exact Prod.ext hi hj
    have htile_cov : ∀ u : ℝ × ℝ, ∃ ij : ℤ × ℤ, u ∈ tile ij := fun u =>
      ⟨(Int.floor (4 * u.1), Int.floor (4 * u.2)),
       ⟨by linarith [Int.floor_le (4 * u.1)],
        by push_cast; linarith [Int.lt_floor_add_one (4 * u.1)]⟩,
       ⟨by linarith [Int.floor_le (4 * u.2)],
        by push_cast; linarith [Int.lt_floor_add_one (4 * u.2)]⟩⟩
    have hbuild : ∀ (c d : ℝ), 0 ≤ c → c < d → d ≤ 1 → ∃ ν : Measure (ℝ × ℝ),
          ν.IsAddLeftInvariant ∧ MeasureTheory.IsFiniteMeasureOnCompacts ν ∧
          (∀ (E : Set (ℝ × ℝ)), MeasurableSet E →
            ν E = ∑' ij : ℤ × ℤ, rHs (gBs m) (sPt m c d (E ∩ tile ij))) ∧
          (∀ (E : Set (ℝ × ℝ)), MeasurableSet E → smallEuclid E → ν E = rHs (gBs m) (sPt m c d E)) ∧
          ν ((fun u : ℝ × ℝ => lLn m u.1 u.2) '' (Set.Ico 0 1 ×ˢ Set.Ico 0 1)) =
            rHs (gBs m) (slb m c d) := by
      intro c d hc0 hcd hd1; have hlen : d - c ≤ 1 := by linarith
      choose hpm coord hcm hceq hpre using fun ij : ℤ × ℤ =>
        measurableSet_slabPatch m hcd hlen (hotile_open ij) (hotile_sm ij)
          (htile_sub ij) (htile_meas ij)
      let μ := rHs (gBs m)
      let ν : Measure (ℝ × ℝ) := Measure.sum fun ij : ℤ × ℤ =>
        (μ.restrict (sPt m c d (tile ij))).map (coord ij)
      have hν_apply : ∀ (E : Set (ℝ × ℝ)), MeasurableSet E →
          ν E = ∑' ij : ℤ × ℤ, μ (sPt m c d (E ∩ tile ij)) := by
        intro E hE; rw [Measure.sum_apply _ hE]; refine tsum_congr fun ij => ?_
        rw [Measure.map_apply (hcm ij) hE, Measure.restrict_apply ((hcm ij) hE)]; congr 1
        ext p; constructor
        · rintro ⟨hpA, x, ⟨hx1, hx2, hxT⟩, hxp⟩
          rw [Set.mem_preimage, hceq ij p hx1 hx2 (htile_sub ij hxT) hxp] at hpA
          exact ⟨x, ⟨hx1, hx2, hpA, hxT⟩, hxp⟩
        · rintro ⟨x, ⟨hx1, hx2, hxE, hxT⟩, hxp⟩; refine ⟨?_, x, ⟨hx1, hx2, hxT⟩, hxp⟩
          rw [Set.mem_preimage, hceq ij p hx1 hx2 (htile_sub ij hxT) hxp]; exact hxE
      have hν_small : ∀ (E : Set (ℝ × ℝ)), MeasurableSet E → smallEuclid E →
          ν E = μ (sPt m c d E) := by
        intro E hE hEsm; rw [hν_apply E hE]
        have hdisj : Pairwise (Function.onFun Disjoint fun ij : ℤ × ℤ => sPt m c d (E ∩ tile ij))
          := by
          intro ij kl hne; refine Set.disjoint_left.mpr ?_
          rintro p ⟨x, ⟨hx1, hx2, hxE, hxT⟩, hxp⟩ ⟨y, ⟨hy1, hy2, hyE, hyT⟩, hyp⟩
          have heq := slabPatch_inj m hlen hEsm ⟨hx1, hx2, hxE⟩ ⟨hy1, hy2, hyE⟩ (hxp.trans hyp.symm)
          rw [heq] at hxT; exact Set.disjoint_left.mp (htile_disj hne) hxT hyT
        have hmeas_i : ∀ ij : ℤ × ℤ, MeasurableSet (sPt m c d (E ∩ tile ij)) := fun ij =>
          (measurableSet_slabPatch m hcd hlen (hotile_open ij) (hotile_sm ij)
            (fun _ h => htile_sub ij h.2) (hE.inter (htile_meas ij))).1
        have hunion : (⋃ ij : ℤ × ℤ, sPt m c d (E ∩ tile ij)) = sPt m c d E := by
          ext p; constructor
          · rintro ⟨_, ⟨ij, rfl⟩, x, ⟨hx1, hx2, hxE, _⟩, hxp⟩; exact ⟨x, ⟨hx1, hx2, hxE⟩, hxp⟩
          · rintro ⟨x, ⟨hx1, hx2, hxE⟩, hxp⟩; rcases htile_cov (x.2.1, x.2.2) with ⟨ij, hij⟩
            exact Set.mem_iUnion.mpr ⟨ij, x, ⟨hx1, hx2, hxE, hij⟩, hxp⟩
        rw [← MeasureTheory.measure_iUnion hdisj hmeas_i, hunion]
      have hν_inv : ν.IsAddLeftInvariant := by
        refine ⟨fun v => Measure.ext fun A hA => ?_⟩
        rw [Measure.map_apply (measurable_const_add v) hA]
        have hpart : ∀ (B : Set (ℝ × ℝ)), MeasurableSet B →
            ν B = ∑' kl : ℤ × ℤ, ν (B ∩ tile kl) := fun B hB => by
          have hun : B = ⋃ kl : ℤ × ℤ, (B ∩ tile kl) := by
            ext u; constructor
            · intro hu; rcases htile_cov u with ⟨kl, hkl⟩; exact Set.mem_iUnion.mpr ⟨kl, hu, hkl⟩
            · rintro ⟨_, ⟨kl, rfl⟩, hu, _⟩; exact hu
          conv_lhs => rw [hun]
          exact MeasureTheory.measure_iUnion
            (fun i j hij => (htile_disj hij).mono Set.inter_subset_right Set.inter_subset_right)
            (fun kl => hB.inter (htile_meas kl))
        have hpre_eq : (v + ·) ⁻¹' A =
            ⋃ kl : ℤ × ℤ, (fun u : ℝ × ℝ => (u.1 + (-v.1), u.2 + (-v.2))) '' (A ∩ tile kl) := by
          ext u; constructor
          · intro hu; rcases htile_cov (v + u) with ⟨kl, hkl⟩
            exact Set.mem_iUnion.mpr ⟨kl, v + u, ⟨hu, hkl⟩, by ext <;> simp⟩
          · rintro ⟨_, ⟨kl, rfl⟩, w, ⟨hwA, _⟩, rfl⟩
            have hvw : v + (w.1 + -v.1, w.2 + -v.2) = w := by ext <;> dsimp <;> ring1
            simpa only [Set.mem_preimage, hvw] using hwA
        have htr_meas : ∀ kl, MeasurableSet
            ((fun u : ℝ × ℝ => (u.1 + (-v.1), u.2 + (-v.2))) '' (A ∩ tile kl)) := fun kl => by
          have heq : (fun u : ℝ × ℝ => (u.1 + (-v.1), u.2 + (-v.2))) '' (A ∩ tile kl) =
              (v + ·) ⁻¹' (A ∩ tile kl) := by
            ext u; constructor
            · rintro ⟨w, hw, rfl⟩
              have hvw : v + (w.1 + -v.1, w.2 + -v.2) = w := by ext <;> dsimp <;> ring1
              simpa only [Set.mem_preimage, hvw] using hw
            · intro hu; exact ⟨v + u, hu, by ext <;> simp⟩
          rw [heq]; exact (hA.inter (htile_meas kl)).preimage (measurable_const_add v)
        have htr_disj : Pairwise (Function.onFun Disjoint fun kl : ℤ × ℤ =>
            (fun u : ℝ × ℝ => (u.1 + (-v.1), u.2 + (-v.2))) '' (A ∩ tile kl)) := by
          intro i j hij; refine Set.disjoint_left.mpr ?_
          rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
          have hw : w₁ = w₂ := by
            ext
            · have := congrArg Prod.fst heq; dsimp at this; linarith
            · have := congrArg Prod.snd heq; dsimp at this; linarith
          rw [hw] at hw₁; exact Set.disjoint_left.mp (htile_disj hij) hw₁.2 hw₂.2
        rw [hpre_eq, MeasureTheory.measure_iUnion htr_disj htr_meas, hpart A hA]
        refine tsum_congr fun kl => ?_
        have hsm1 : smallEuclid (A ∩ tile kl) := fun u hu w hw =>
          hotile_sm kl u (htile_sub kl hu.2) w (htile_sub kl hw.2)
        have hsm2 : smallEuclid
            ((fun u : ℝ × ℝ => (u.1 + (-v.1), u.2 + (-v.2))) '' (A ∩ tile kl)) := by
          rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
          dsimp only; convert hsm1 u hu w hw using 2 <;> ring1
        rw [hν_small _ (htr_meas kl) hsm2, hν_small _ (hA.inter (htile_meas kl)) hsm1,
          rHs_shift m hcd hlen (-v.1, -v.2) (A ∩ tile kl)]
      have hν_fin : MeasureTheory.IsFiniteMeasureOnCompacts ν := by
        refine ⟨fun K hK => ?_⟩
        have hcovK : K ⊆ ⋃ u : ℝ × ℝ, (otile (Int.floor (4 * u.1), Int.floor (4 * u.2))) :=
          fun u _ => Set.mem_iUnion.mpr ⟨u, htile_sub _
            ⟨⟨by linarith [Int.floor_le (4 * u.1)],
              by push_cast; linarith [Int.lt_floor_add_one (4 * u.1)]⟩,
             ⟨by linarith [Int.floor_le (4 * u.2)],
              by push_cast; linarith [Int.lt_floor_add_one (4 * u.2)]⟩⟩⟩
        rcases hK.elim_finite_subcover _ (fun u => hotile_open _) hcovK with ⟨G, hG⟩
        calc ν K ≤ ν (⋃ u ∈ G, otile (Int.floor (4 * u.1), Int.floor (4 * u.2))) :=
              MeasureTheory.measure_mono hG
          _ ≤ ∑ u ∈ G, ν (otile (Int.floor (4 * u.1), Int.floor (4 * u.2))) :=
              MeasureTheory.measure_biUnion_finset_le G _
          _ < ⊤ := ENNReal.sum_lt_top.mpr fun u _ => by
              rw [hν_small _ (hotile_open _).measurableSet (hotile_sm _)]
              exact (MeasureTheory.measure_mono (Set.subset_univ _)).trans_lt
                (riemHaus_univ_lt_top (gBs m))
      let F : Set (ℝ × ℝ) := (fun u : ℝ × ℝ => lLn m u.1 u.2) '' (Set.Ico 0 1 ×ˢ Set.Ico 0 1)
      have hF_meas : MeasurableSet F := by
        have heq : F = lIv m ⁻¹' (Set.Ico 0 1 ×ˢ Set.Ico 0 1) := by
          ext w; constructor
          · rintro ⟨u, hu, rfl⟩; change lIv m (lLn m u.1 u.2) ∈ Set.Ico 0 1 ×ˢ Set.Ico 0 1
            rwa [latInv_latLin m u.1 u.2]
          · intro hw; exact ⟨lIv m w, hw, latLin_latInv m w⟩
        rw [heq]
        exact (measurableSet_Ico.prod measurableSet_Ico).preimage
          (by unfold lIv; fun_prop : Continuous (lIv m)).measurable
      have hF_inj : ∀ {x y : ℝ × ℝ × ℝ}, c < x.1 → x.1 < d → (x.2.1, x.2.2) ∈ F →
          c < y.1 → y.1 < d → (y.2.1, y.2.2) ∈ F → sMk m x = sMk m y → x = y := by
        intro x y hx1 hx2 ⟨ux, hux, hux_eq⟩ hy1 hy2 ⟨uy, huy, huy_eq⟩ heq
        rcases slab_theta_unique m hlen ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ heq with ⟨_, p1, q1, hact⟩
        have hlat : lLn m uy.1 uy.2 = lLn m (ux.1 + (p1 : ℝ)) (ux.2 + (q1 : ℝ)) := by
          dsimp only at hux_eq huy_eq
          rw [latLin_add, hux_eq, huy_eq]
          simp only [solAct, Int.cast_zero, zero_mul, neg_zero, exp_zero, one_mul] at hact; ext
          · exact congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hact
          · exact congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hact
        have huv := congrArg (lIv m) hlat; rw [latInv_latLin, latInv_latLin] at huv
        have hp0 : p1 = 0 := by
          have he1 : uy.1 = ux.1 + (p1 : ℝ) := congrArg Prod.fst huv
          have z1 : (-1 : ℤ) < p1 := by
            exact_mod_cast (show (-1 : ℝ) < (p1 : ℝ) by linarith [hux.1.2, huy.1.1])
          have z2 : p1 < 1 := by exact_mod_cast (show (p1 : ℝ) < 1 by linarith [hux.1.1, huy.1.2])
          omega
        have hq0 : q1 = 0 := by
          have he2 : uy.2 = ux.2 + (q1 : ℝ) := congrArg Prod.snd huv
          have z1 : (-1 : ℤ) < q1 := by
            exact_mod_cast (show (-1 : ℝ) < (q1 : ℝ) by linarith [hux.2.2, huy.2.1])
          have z2 : q1 < 1 := by exact_mod_cast (show (q1 : ℝ) < 1 by linarith [hux.2.1, huy.2.2])
          omega
        subst hp0; subst hq0; have hl0 : lVc m 0 0 = (0, 0) := by unfold lVc lLn; simp
        rw [hact]; simp [solAct, hl0]
      have hν_F : ν F = μ (slb m c d) := by
        rw [hν_apply F hF_meas]
        have hdisj : Pairwise (Function.onFun Disjoint fun ij : ℤ × ℤ => sPt m c d (F ∩ tile ij))
          := by
          intro ij kl hne; refine Set.disjoint_left.mpr ?_
          rintro p ⟨x, ⟨hx1, hx2, hxF, hxT⟩, hxp⟩ ⟨y, ⟨hy1, hy2, hyF, hyT⟩, hyp⟩
          have heq := hF_inj hx1 hx2 hxF hy1 hy2 hyF (hxp.trans hyp.symm); rw [heq] at hxT
          exact Set.disjoint_left.mp (htile_disj hne) hxT hyT
        have hmeas_i : ∀ ij : ℤ × ℤ, MeasurableSet (sPt m c d (F ∩ tile ij)) := fun ij =>
          (measurableSet_slabPatch m hcd hlen (hotile_open ij) (hotile_sm ij)
            (fun _ h => htile_sub ij h.2) (hF_meas.inter (htile_meas ij))).1
        have hunion : (⋃ ij : ℤ × ℤ, sPt m c d (F ∩ tile ij)) = slb m c d := by
          ext p; constructor
          · rintro ⟨_, ⟨ij, rfl⟩, x, ⟨hx1, hx2, _⟩, hxp⟩; exact ⟨x, ⟨hx1, hx2⟩, hxp⟩
          · rintro ⟨x, ⟨hx1, hx2⟩, hxp⟩; let uv := lIv m (x.2.1, x.2.2)
            let p1 : ℤ := -Int.floor uv.1; let q1 : ℤ := -Int.floor uv.2
            let w := lLn m (uv.1 + (p1 : ℝ)) (uv.2 + (q1 : ℝ))
            have hwF : w ∈ F := ⟨(uv.1 + (p1 : ℝ), uv.2 + (q1 : ℝ)),
              ⟨⟨by simp [p1]; linarith [Int.floor_le uv.1],
                by simp [p1]; linarith [Int.lt_floor_add_one uv.1]⟩,
               ⟨by simp [q1]; linarith [Int.floor_le uv.2],
                by simp [q1]; linarith [Int.lt_floor_add_one uv.2]⟩⟩, rfl⟩
            rcases htile_cov w with ⟨ij, hij⟩
            have hwx : (x.1, w.1, w.2) = solAct m (0, p1, q1) x := by
              have hl := latLin_add m uv.1 uv.2 (p1 : ℝ) (q1 : ℝ)
              have hli : lLn m uv.1 uv.2 = (x.2.1, x.2.2) := latLin_latInv m (x.2.1, x.2.2)
              simp only [w, hl, hli, solAct, Int.cast_zero, add_zero, zero_mul, neg_zero, exp_zero,
                one_mul]; rfl
            exact Set.mem_iUnion.mpr ⟨ij, (x.1, w.1, w.2), ⟨hx1, hx2, hwF, hij⟩,
              (Quotient.sound (s := sRl m) ⟨(0, p1, q1), hwx.symm⟩).symm.trans hxp⟩
        rw [← MeasureTheory.measure_iUnion hdisj hmeas_i, hunion]
      exact ⟨ν, hν_inv, hν_fin, hν_apply, hν_small, hν_F⟩
    rcases hbuild a₀ b₀ ha₀ hab₀ hb₀ with ⟨ν₁, hinv₁, hfin₁, _, hsm₁, hF₁⟩
    rcases hbuild (a₀ + d₀) (b₀ + d₀) (by linarith) (by linarith) hbd₀ with
      ⟨ν₂, hinv₂, hfin₂, _, hsm₂, hF₂⟩
    have hvol_haar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
      let ef : (Fin 2 → ℝ) ≃+ (ℝ × ℝ) :=
        { toEquiv := finTwoArrowEquiv ℝ
          map_add' := fun _ _ => rfl }
      rw [← (MeasureTheory.volume_preserving_finTwoArrow ℝ).map_eq]
      exact ef.isAddHaarMeasure_map volume ((continuous_apply 0).prodMk (continuous_apply 1))
        (continuous_pi fun i => by fin_cases i; exacts [continuous_fst, continuous_snd])
    have hhaar_of : ∀ (ν : Measure (ℝ × ℝ)),
        [MeasureTheory.IsFiniteMeasureOnCompacts ν] → [ν.IsAddLeftInvariant] →
        ∃ f : NNReal, ν = f • (volume : Measure (ℝ × ℝ)) :=
      fun ν [_] [_] =>
        let step [(volume : Measure (ℝ × ℝ)).IsAddHaarMeasure] :
            ∃ f : NNReal, ν = f • (volume : Measure (ℝ × ℝ)) :=
          ⟨Measure.addHaarScalarFactor ν volume, Measure.isAddLeftInvariant_eq_smul ν volume⟩
        @step hvol_haar
    rcases @hhaar_of ν₁ hfin₁ hinv₁ with ⟨f₁, hhaar₁⟩
    rcases @hhaar_of ν₂ hfin₂ hinv₂ with ⟨f₂, hhaar₂⟩; let s := exp (d₀ * lam m)
    have hs_pos : 0 < s := exp_pos _; let h : ℝ := 1 / (4 * s); have hh : 0 < h := by positivity
    have hsh : s * h = 1 / 4 := by simp only [h]; field_simp
    have hh_le : h ≤ 1 / 4 := by
      have hs1 : 1 ≤ s := Real.one_le_exp (mul_nonneg hd₀ ((lam_nonneg m)))
      calc h ≤ s * h := le_mul_of_one_le_left hh.le hs1
        _ = 1 / 4 := hsh
    let B₁ : Set (ℝ × ℝ) := Set.Ioo 0 h ×ˢ Set.Ioo 0 (s * h)
    let B₂ : Set (ℝ × ℝ) := Set.Ioo 0 (s * h) ×ˢ Set.Ioo 0 h
    have hB1_sm : smallEuclid B₁ := fun u ⟨hu1, hu2⟩ v ⟨hv1, hv2⟩ => by
      have h1 : |u.1 - v.1| ≤ 1 / 4 :=
        abs_le.mpr ⟨by linarith [hu1.1, hv1.2], by linarith [hu1.2, hv1.1]⟩
      have h2 : |u.2 - v.2| ≤ 1 / 4 :=
        abs_le.mpr ⟨by linarith [hu2.1, hv2.2], by linarith [hu2.2, hv2.1]⟩
      nlinarith [sq_abs (u.1 - v.1), sq_abs (u.2 - v.2), abs_nonneg (u.1 - v.1),
        abs_nonneg (u.2 - v.2)]
    have hB2_sm : smallEuclid B₂ := fun u ⟨hu1, hu2⟩ v ⟨hv1, hv2⟩ => by
      have h1 : |u.1 - v.1| ≤ 1 / 4 :=
        abs_le.mpr ⟨by linarith [hu1.1, hv1.2], by linarith [hu1.2, hv1.1]⟩
      have h2 : |u.2 - v.2| ≤ 1 / 4 :=
        abs_le.mpr ⟨by linarith [hu2.1, hv2.2], by linarith [hu2.2, hv2.1]⟩
      nlinarith [sq_abs (u.1 - v.1), sq_abs (u.2 - v.2), abs_nonneg (u.1 - v.1),
        abs_nonneg (u.2 - v.2)]
    have hbox_eq : ν₁ B₁ = ν₂ B₂ := by
      rw [hsm₁ B₁ (measurableSet_Ioo.prod measurableSet_Ioo) hB1_sm,
        hsm₂ B₂ (measurableSet_Ioo.prod measurableSet_Ioo) hB2_sm]
      exact riemHaus_base_slabPatch_scale_box m ha₀ hab₀ hb₀ hd₀ hbd₀ hh hsh.le
    have hvol1 : (volume : Measure (ℝ × ℝ)) B₁ =
        ofR (h * (s * h)) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, sub_zero,
        sub_zero, ofR, ENNReal.ofReal_mul hh.le]
    have hvol2 : (volume : Measure (ℝ × ℝ)) B₂ =
        ofR (h * (s * h)) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, sub_zero,
        sub_zero,
        ← ENNReal.ofReal_mul (mul_pos hs_pos hh).le, mul_comm]
    have hv_ne0 : ofR (h * (s * h)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (mul_pos hh (mul_pos hs_pos hh))).ne'
    have hv_top : ofR (h * (s * h)) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hfac : f₁ = f₂ := by
      have h1 : (f₁ : ENNReal) * ofR (h * (s * h)) =
          (f₂ : ENNReal) * ofR (h * (s * h)) := by
        have e1 := congrArg (fun μ : Measure (ℝ × ℝ) => μ B₁) hhaar₁
        have e2 := congrArg (fun μ : Measure (ℝ × ℝ) => μ B₂) hhaar₂
        simp only [Measure.smul_apply, hvol1, hvol2] at e1 e2
        change (f₁ : ENNReal) * _ = (f₂ : ENNReal) * _ at *
        exact e1.symm.trans (hbox_eq.trans e2)
      exact ENNReal.coe_inj.mp ((ENNReal.mul_left_inj hv_ne0 hv_top).mp
        (by simpa only [mul_comm] using h1))
    have hν_eq : ν₁ = ν₂ := by rw [hhaar₁, hhaar₂, hfac]
    rw [← hF₁, ← hF₂, hν_eq]
  by_cases hδ : 0 ≤ δ
  · exact hpos_delta ha0 hab hb1 hδ hbδ
  · have h := hpos_delta haδ (by linarith) hbδ (show 0 ≤ -δ by linarith) (by linarith)
    simp only [add_neg_cancel_right] at h; exact h.symm
private lemma riemHaus_univ_eq_sum_slabs {m : ℕ} (g : SmoothMetric 6 (Mf m)) {N : ℕ}
    (hN : 1 ≤ N) :
    rHs g Set.univ =
      ∑ k : Fin N, rHs g (slb m ((k.1 : ℝ) / (N : ℝ)) (((k.1 : ℝ) + 1) / (N : ℝ))) := by
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let S : Fin N → Set (Mf m) := fun k => slb m ((k.1 : ℝ) / (N : ℝ)) (((k.1 : ℝ) + 1) / (N : ℝ))
  let Z : Fin N → Set (Mf m) := fun k => slice m ((k.1 : ℝ) / (N : ℝ))
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact disjoint_slab m (by positivity)
        (div_le_div_of_nonneg_right (by exact_mod_cast hlt) hNp.le)
        ((div_le_one hNp).mpr (by exact_mod_cast j.2))
    · exact (disjoint_slab m (by positivity)
        (div_le_div_of_nonneg_right (by exact_mod_cast hgt) hNp.le)
        ((div_le_one hNp).mpr (by exact_mod_cast i.2))).symm
  have hsum : rHs g (⋃ k : Fin N, S k) = ∑ k : Fin N, rHs g (S k) := by
    rw [MeasureTheory.measure_iUnion hdisj (fun k => measurableSet_slab m _ _), tsum_fintype]
  have hcov : (Set.univ : Set (Mf m)) ⊆ (⋃ k : Fin N, S k) ∪ (⋃ k : Fin N, Z k) := by
    intro p _; rcases Quotient.exists_rep p.1 with ⟨x, hxp⟩; let r : ℤ := -Int.floor x.1
    let y := solAct m (r, 0, 0) x
    have hyp : sMk m y = p.1 := (Quotient.sound (s := sRl m) ⟨(r, 0, 0), rfl⟩).symm.trans hxp
    have hy0 : 0 ≤ y.1 := by
      change 0 ≤ x.1 + (r : ℝ); simp only [r, Int.cast_neg]; linarith [Int.floor_le x.1]
    have hy1 : y.1 < 1 := by
      change x.1 + (r : ℝ) < 1; simp only [r, Int.cast_neg]; linarith [Int.lt_floor_add_one x.1]
    let k0 : ℕ := Int.toNat (Int.floor ((N : ℝ) * y.1))
    have hfl_nn : 0 ≤ Int.floor ((N : ℝ) * y.1) := Int.floor_nonneg.mpr (by positivity)
    have hk0_cast : (k0 : ℝ) = (Int.floor ((N : ℝ) * y.1) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hfl_nn
    have hk0_lt : k0 < N := by
      have h1 : Int.floor ((N : ℝ) * y.1) < (N : ℤ) := Int.floor_lt.mpr (by push_cast; nlinarith)
      omega
    let kf : Fin N := ⟨k0, hk0_lt⟩
    have hle : (kf.1 : ℝ) / (N : ℝ) ≤ y.1 := by
      rw [div_le_iff₀ hNp, mul_comm]; change (k0 : ℝ) ≤ _; rw [hk0_cast]; exact Int.floor_le _
    have hlt : y.1 < ((kf.1 : ℝ) + 1) / (N : ℝ) := by
      rw [lt_div_iff₀ hNp, mul_comm]
      change _ < (k0 : ℝ) + 1; rw [hk0_cast]; exact Int.lt_floor_add_one _
    rcases eq_or_lt_of_le hle with heq | hgt
    · exact Or.inr (Set.mem_iUnion.mpr ⟨kf, y, heq.symm, hyp⟩)
    · exact Or.inl (Set.mem_iUnion.mpr ⟨kf, y, ⟨hgt, hlt⟩, hyp⟩)
  have hZ0 : rHs g (⋃ k : Fin N, Z k) = 0 := le_antisymm ((MeasureTheory.measure_iUnion_le Z).trans
      (by simp [Z, riemHaus_slice_zero])) bot_le
  rw [← hsum]; refine le_antisymm ?_ (MeasureTheory.measure_mono (Set.subset_univ _))
  calc rHs g Set.univ
      ≤ rHs g ((⋃ k : Fin N, S k) ∪ (⋃ k : Fin N, Z k)) := MeasureTheory.measure_mono hcov
    _ ≤ rHs g (⋃ k : Fin N, S k) + rHs g (⋃ k : Fin N, Z k) := MeasureTheory.measure_union_le _ _
    _ = rHs g (⋃ k : Fin N, S k) := by rw [hZ0, add_zero]
private lemma vol_eq (m : ℕ) (t : Time) : metricVolume (gFm m t) =
      metricVolume (gBs m) * ofR (∫ θ in (0 : ℝ)..1, uDl m θ ^ 3) := by
  set V₀ : ℝ := (rHs (gBs m) Set.univ).toReal
  have hV₀_top : rHs (gBs m) Set.univ ≠ ⊤ := (riemHaus_univ_lt_top (gBs m)).ne
  have hV₀_pos : 0 < V₀ := ENNReal.toReal_pos (rHs_pos m).ne' hV₀_top; set w : ℝ → ℝ := wFm m t
  have hw_cont : Continuous (fun θ : ℝ => w θ ^ 3) := (wFm_sm m t).continuous.pow 3
  have hint_per : ∫ θ in (0 : ℝ)..1, w θ ^ 3 = ∫ θ in (0 : ℝ)..1, uDl m θ ^ 3 := by
    rcases uSpc m with ⟨_, _, _, _, _, _, _, _, _, _, _, hup, _, _, _, _⟩
    let sh : ℝ := 1 / 2 + bet m * t.1; let g3 : ℝ → ℝ := fun θ => uDl m θ ^ 3
    have hg3_cont : Continuous g3 := (uDel_smooth m).continuous.pow 3
    have h1 : ∫ θ in (0 : ℝ)..1, w θ ^ 3 = ∫ θ in sh..(1 + sh), g3 θ := by
      simpa only [w, wFm, g3, sh, add_assoc, zero_add] using
        intervalIntegral.integral_comp_add_right g3 sh (a := (0 : ℝ)) (b := 1)
    have h2 : ∫ θ in (1 : ℝ)..(1 + sh), g3 θ = ∫ θ in (0 : ℝ)..sh, g3 θ := by
      have hper3 : ∀ θ, g3 (θ + 1) = g3 θ := fun θ => by dsimp only [g3]; rw [hup θ]
      have hc := intervalIntegral.integral_comp_add_right g3 1 (a := (0 : ℝ)) (b := sh)
      simp only [hper3, zero_add, add_comm sh 1] at hc; exact hc.symm
    have h3 := (intervalIntegral.integral_add_adjacent_intervals
      (hg3_cont.intervalIntegrable (μ := volume) sh 0)
      (hg3_cont.intervalIntegrable (μ := volume) 0 1)).symm
    have h4 := (intervalIntegral.integral_add_adjacent_intervals
      (hg3_cont.intervalIntegrable (μ := volume) sh 1)
      (hg3_cont.intervalIntegrable (μ := volume) 1 (1 + sh))).symm
    rw [h1, h4, h3, h2, intervalIntegral.integral_symm 0 sh]; ring
  have hint_nn : 0 ≤ ∫ θ in (0 : ℝ)..1, w θ ^ 3 :=
    intervalIntegral.integral_nonneg zero_le_one fun θ _ => pow_nonneg (wFm_ps m t θ).le 3
  set Vt : ℝ := (rHs (gFm m t) Set.univ).toReal
  have hVt_top : rHs (gFm m t) Set.univ ≠ ⊤ := (riemHaus_univ_lt_top (gFm m t)).ne
  have hreal : Vt = V₀ * ∫ θ in (0 : ℝ)..1, w θ ^ 3 := by
    refine eq_of_abs_sub_nonpos (le_of_forall_pos_le_add fun ε hε => ?_)
    rw [zero_add]
    have huc := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
        hw_cont.continuousOn)
      (ε / V₀) (div_pos hε hV₀_pos)
    rcases huc with ⟨δ, hδ, hδ_uc⟩; rcases exists_nat_gt (1 / δ) with ⟨N₀, hN₀⟩; let N : ℕ := N₀ + 1
    have hN1 : 1 ≤ N := Nat.succ_pos N₀; have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hNδ : 1 / (N : ℝ) < δ := by
      rw [div_lt_iff₀ hNp]; have h1 : 1 < (N₀ : ℝ) * δ := (div_lt_iff₀ hδ).mp hN₀
      have h2 : (N₀ : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self N₀
      nlinarith
    have hbase_slab : ∀ k : Fin N, (rHs (gBs m)
          (slb m ((k.1 : ℝ) / (N : ℝ)) (((k.1 : ℝ) + 1) / (N : ℝ)))).toReal =
        V₀ / (N : ℝ) := by
      have heq0 : ∀ k : Fin N,
          rHs (gBs m) (slb m ((k.1 : ℝ) / (N : ℝ)) (((k.1 : ℝ) + 1) / (N : ℝ))) =
          rHs (gBs m) (slb m 0 (1 / (N : ℝ))) := fun k => by
        have h := rHs_slab m (a := 0) (b := 1 / (N : ℝ))
          (δ := (k.1 : ℝ) / (N : ℝ)) le_rfl (by positivity)
          ((div_le_one hNp).mpr (by exact_mod_cast hN1)) (by positivity)
          (by rw [← add_div, add_comm]; exact (div_le_one hNp).mpr (by exact_mod_cast k.2))
        simpa only [zero_add, ← add_div, add_comm (1 : ℝ)] using h.symm
      have hsum := riemHaus_univ_eq_sum_slabs (gBs m) hN1
      simp only [heq0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have hs_top : rHs (gBs m) (slb m 0 (1 / (N : ℝ))) ≠ ⊤ :=
        ((MeasureTheory.measure_mono (Set.subset_univ _)).trans_lt
          (riemHaus_univ_lt_top (gBs m))).ne
      have htr : V₀ = (N : ℝ) * (rHs (gBs m) (slb m 0 (1 / (N : ℝ)))).toReal := by
        simpa only [V₀, ENNReal.toReal_mul, ENNReal.toReal_natCast] using
          congrArg ENNReal.toReal hsum
      intro k; rw [heq0 k]; rw [eq_div_iff hNp.ne']; linarith
    have hVt_sum : Vt = ∑ k : Fin N, (rHs (gFm m t)
          (slb m ((k.1 : ℝ) / (N : ℝ)) (((k.1 : ℝ) + 1) / (N : ℝ)))).toReal := by
      have hsum := riemHaus_univ_eq_sum_slabs (gFm m t) hN1
      simpa only [Vt] using (congrArg ENNReal.toReal hsum).trans (ENNReal.toReal_sum fun k _ =>
          ((MeasureTheory.measure_mono (Set.subset_univ _)).trans_lt
            (riemHaus_univ_lt_top (gFm m t))).ne)
    have hint_sum : (∫ θ in (0 : ℝ)..1, w θ ^ 3) = ∑ k : Fin N,
        ∫ θ in ((k.1 : ℝ) / (N : ℝ))..(((k.1 : ℝ) + 1) / (N : ℝ)), w θ ^ 3 := by
      have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ =>
        (k : ℝ) / (N : ℝ)) (μ := volume) (f := fun θ => w θ ^ 3) (n := N)
        (fun k _ => hw_cont.intervalIntegrable _ _)
      simp only [Nat.cast_zero, zero_div, div_self hNp.ne', Nat.cast_add, Nat.cast_one] at hadj
      rw [← hadj, ← Fin.sum_univ_eq_sum_range (fun k : ℕ =>
        ∫ θ in ((k : ℝ) / (N : ℝ))..(((k : ℝ) + 1) / (N : ℝ)), w θ ^ 3) N]
    rw [hVt_sum, hint_sum, mul_sum, ← sum_sub_distrib]; refine (abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ k : Fin N,
        |(rHs (gFm m t)
            (slb m ((k.1 : ℝ) / (N : ℝ)) (((k.1 : ℝ) + 1) / (N : ℝ)))).toReal -
          V₀ * ∫ θ in ((k.1 : ℝ) / (N : ℝ))..(((k.1 : ℝ) + 1) / (N : ℝ)), w θ ^ 3| ≤
        ε / (N : ℝ) := fun k => by
      let ak : ℝ := (k.1 : ℝ) / (N : ℝ); let bk : ℝ := ((k.1 : ℝ) + 1) / (N : ℝ)
      have hak0 : 0 ≤ ak := by positivity
      have hbk1 : bk ≤ 1 := (div_le_one hNp).mpr (by exact_mod_cast k.2)
      have hlen_k : bk - ak = 1 / (N : ℝ) := by simp only [ak, bk]; ring
      have habk : ak < bk := by linarith [show 0 < 1 / (N : ℝ) by positivity]
      rcases isCompact_Icc.exists_isMinOn ⟨ak, le_rfl, habk.le⟩
        (wFm_sm m t).continuous.continuousOn with ⟨θ₁, hθ₁, hmin⟩
      rcases isCompact_Icc.exists_isMaxOn ⟨ak, le_rfl, habk.le⟩
        (wFm_sm m t).continuous.continuousOn with ⟨θ₂, hθ₂, hmax⟩
      have hc1 : 0 < w θ₁ := wFm_ps m t θ₁; have hc2 : 0 < w θ₂ := wFm_ps m t θ₂
      have hbd := rHs_bds m habk (by linarith) w
        (wFm_sm m t) (wFm_pr m t) (wFm_ps m t) hc1
        (fun θ hθ => hmin ⟨hθ.1.le, hθ.2.le⟩) (fun θ hθ => hmax ⟨hθ.1.le, hθ.2.le⟩)
      have hs_b_top : rHs (gBs m) (slb m ak bk) ≠ ⊤ :=
        ((MeasureTheory.measure_mono (Set.subset_univ _)).trans_lt
          (riemHaus_univ_lt_top (gBs m))).ne
      have hs_t_top : rHs (gFm m t) (slb m ak bk) ≠ ⊤ :=
        ((MeasureTheory.measure_mono (Set.subset_univ _)).trans_lt
          (riemHaus_univ_lt_top (gFm m t))).ne
      have hv_lo : w θ₁ ^ 3 * (V₀ / (N : ℝ)) ≤
          (rHs (gFm m t) (slb m ak bk)).toReal := by
        have := ENNReal.toReal_mono hs_t_top hbd.1
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos hc1 3).le, hbase_slab k] at this
      have hv_hi : (rHs (gFm m t) (slb m ak bk)).toReal ≤
          w θ₂ ^ 3 * (V₀ / (N : ℝ)) := by
        have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs_b_top) hbd.2
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos hc2 3).le, hbase_slab k] at this
      have hi_lo : w θ₁ ^ 3 * (1 / (N : ℝ)) ≤ ∫ θ in ak..bk, w θ ^ 3 := by
        have h1 : ∫ _ in ak..bk, w θ₁ ^ 3 ≤ ∫ θ in ak..bk, w θ ^ 3 :=
          intervalIntegral.integral_mono_on habk.le (intervalIntegrable_const)
            (hw_cont.intervalIntegrable _ _) fun θ hθ =>
              pow_le_pow_left₀ hc1.le (hmin hθ) 3
        simpa only [intervalIntegral.integral_const, smul_eq_mul, hlen_k, mul_comm] using h1
      have hi_hi : ∫ θ in ak..bk, w θ ^ 3 ≤ w θ₂ ^ 3 * (1 / (N : ℝ)) := by
        have h1 : ∫ θ in ak..bk, w θ ^ 3 ≤ ∫ _ in ak..bk, w θ₂ ^ 3 :=
          intervalIntegral.integral_mono_on habk.le (hw_cont.intervalIntegrable _ _)
            (intervalIntegrable_const) fun θ hθ =>
              pow_le_pow_left₀ (wFm_ps m t θ).le (hmax hθ) 3
        simpa only [intervalIntegral.integral_const, smul_eq_mul, hlen_k, mul_comm] using h1
      have hosc : w θ₂ ^ 3 - w θ₁ ^ 3 ≤ ε / V₀ := by
        have hd12 : dist θ₂ θ₁ < δ := by
          rw [Real.dist_eq]
          have : |θ₂ - θ₁| ≤ bk - ak := abs_le.mpr
            ⟨by linarith [hθ₂.1, hθ₁.2], by linarith [hθ₂.2, hθ₁.1]⟩
          linarith
        have h := hδ_uc θ₂ ⟨hak0.trans hθ₂.1, hθ₂.2.trans hbk1⟩ θ₁
          ⟨hak0.trans hθ₁.1, hθ₁.2.trans hbk1⟩ hd12
        rw [Real.dist_eq] at h; exact (le_abs_self _).trans h.le
      have hvi_lo : V₀ * (w θ₁ ^ 3 * (1 / (N : ℝ))) ≤ V₀ * ∫ θ in ak..bk, w θ ^ 3 :=
        mul_le_mul_of_nonneg_left hi_lo hV₀_pos.le
      have hvi_hi : V₀ * ∫ θ in ak..bk, w θ ^ 3 ≤ V₀ * (w θ₂ ^ 3 * (1 / (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hi_hi hV₀_pos.le
      have hgap : (w θ₂ ^ 3 - w θ₁ ^ 3) * (V₀ / (N : ℝ)) ≤ ε / (N : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hosc (div_pos hV₀_pos hNp).le
        have h2 : ε / V₀ * (V₀ / (N : ℝ)) = ε / (N : ℝ) := by have := hV₀_pos.ne'; field_simp
        rwa [h2] at h1
      refine abs_le.mpr ⟨?_, ?_⟩ <;>
        (have hr1 : V₀ * (w θ₁ ^ 3 * (1 / (N : ℝ))) = w θ₁ ^ 3 * (V₀ / (N : ℝ)) := by ring
         have hr2 : V₀ * (w θ₂ ^ 3 * (1 / (N : ℝ))) = w θ₂ ^ 3 * (V₀ / (N : ℝ)) := by ring
         linarith)
    calc ∑ k : Fin N, _ ≤ ∑ _ : Fin N, (ε / (N : ℝ)) := sum_le_sum fun k _ => hterm k
      _ = ε := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel₀ _ hNp.ne']
  rw [metricVolume_eq_riemHaus, metricVolume_eq_riemHaus, ← hint_per,
    ← ENNReal.ofReal_toReal hVt_top, ← ENNReal.ofReal_toReal hV₀_top,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact congrArg ofR hreal
private lemma vol_cst (m : ℕ) (s t : Time) :
    metricVolume (gFm m s) = metricVolume (gFm m t) := by
  rw [vol_eq, vol_eq]
private lemma vol_pos (m : ℕ) (t : Time) :
    0 < metricVolume (gFm m t) ∧ metricVolume (gFm m t) < ⊤ := by
  refine ⟨?_, riemHaus_univ_lt_top (gFm m t)⟩
  rw [vol_eq, metricVolume_eq_riemHaus]
  rcases uSpc m with ⟨_, umin, _, _, humin0, _, _, _, _, _, _, _, hbounds, _, _, _⟩
  have hint_pos : 0 < ∫ θ in (0 : ℝ)..1, uDl m θ ^ 3 := by
    have hle : ∫ _ in (0 : ℝ)..1, umin ^ 3 ≤ ∫ θ in (0 : ℝ)..1, uDl m θ ^ 3 :=
      intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        (((uDel_smooth m).continuous.pow 3).intervalIntegrable _ _)
        fun θ _ => pow_le_pow_left₀ humin0.le (hbounds θ).1 3
    have hc : ∫ _ in (0 : ℝ)..1, umin ^ 3 = umin ^ 3 := by simp
    linarith [pow_pos humin0 3]
  exact ENNReal.mul_pos (rHs_pos m).ne' (ENNReal.ofReal_pos.mpr hint_pos).ne'

/-! ### Part 5: Ricci covariance, pairwise non-isometry via fibre-systole rigidity, sharp nonpos -/

private lemma cd_ad {n : ℕ} (i : Fin n) {f g : Model n → ℝ} {x : Model n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    cderiv i (fun y => f y + g y) x =
      cderiv i f x + cderiv i g x := by
  have hd : HasFDerivAt (fun y => f y + g y) (fderiv ℝ f x + fderiv ℝ g x) x :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  rw [cd_fd i hd, cd_fd i hf.hasFDerivAt, cd_fd i hg.hasFDerivAt, add_apply]
private lemma cd_ml {n : ℕ} (i : Fin n) {f g : Model n → ℝ} {x : Model n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    cderiv i (fun y => f y * g y) x =
      cderiv i f x * g x + f x * cderiv i g x := by
  have hd : HasFDerivAt (fun y => f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [cd_fd i hd, cd_fd i hf.hasFDerivAt, cd_fd i hg.hasFDerivAt]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring
private lemma cd_sm {n : ℕ} {ι : Type} (s : Finset ι) (i : Fin n)
    {f : ι → Model n → ℝ} {x : Model n} (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    cderiv i (fun y => ∑ a ∈ s, f a y) x =
      ∑ a ∈ s, cderiv i (f a) x := by
  have hd : HasFDerivAt (fun y => ∑ a ∈ s, f a y) (∑ a ∈ s, fderiv ℝ (f a) x) x :=
    HasFDerivAt.fun_sum fun a ha => (hf a ha).hasFDerivAt
  rw [cd_fd i hd, _root_.sum_apply]
  exact sum_congr rfl fun a ha => (cd_fd i (hf a ha).hasFDerivAt).symm
private lemma piLp_eq_sum_single {n : ℕ} (v : Model n) :
    v = ∑ r : Fin n, v r • (esg r 1 : Model n) := by
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp [PiLp.single_apply]
private lemma fderiv_apply_eq_sum_coordDeriv {n : ℕ} {f : Model n → ℝ} {x : Model n}
    (v : Model n) :
    fderiv ℝ f x v = ∑ r : Fin n, v r * cderiv r f x := by
  conv_lhs => rw [piLp_eq_sum_single v]
  rw [map_sum]; refine sum_congr rfl fun r _ => ?_
  rw [map_smul, smul_eq_mul]; rfl
private lemma coordDeriv_comp {n : ℕ} (i : Fin n) {F : Model n → Model n} {ψ : Model n → ℝ}
    {x : Model n} (hF : DifferentiableAt ℝ F x) (hψ : DifferentiableAt ℝ ψ (F x)) :
    cderiv i (fun y => ψ (F y)) x = ∑ r : Fin n, cderiv i (fun y => F y r) x *
        cderiv r ψ (F x) := by
  have hc : HasFDerivAt (fun y => ψ (F y)) ((fderiv ℝ ψ (F x)).comp (fderiv ℝ F x)) x :=
    hψ.hasFDerivAt.comp x hF.hasFDerivAt
  rw [cd_fd i hc, coe_comp, Function.comp_apply, fderiv_apply_eq_sum_coordDeriv]
  refine sum_congr rfl fun r _ => ?_
  congr 1
  have hr : HasFDerivAt (fun y => F y r) ((epr r : Model n →L[ℝ] ℝ).comp (fderiv ℝ F x)) x :=
    (epr r : Model n →L[ℝ] ℝ).hasFDerivAt.comp x hF.hasFDerivAt
  rw [cd_fd i hr]; rfl
private lemma contDiffAt_coordDeriv {n : ℕ} (i : Fin n) {f : Model n → ℝ} {x : Model n}
    (hf : ContDiffAt ℝ ↑(⊤ : ℕ∞) f x) :
    ContDiffAt ℝ ↑(⊤ : ℕ∞) (cderiv i f) x := by
  let ev : (Model n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (esg i 1)
  exact ev.contDiff.contDiffAt.comp x (hf.fderiv_right (by simp))
private lemma ev_c3 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : ContDiffAt ℝ ↑(⊤ : ℕ∞) f x) :
    ∀ᶠ y in nhds x, ContDiffAt ℝ 3 f y :=
  (hf.of_le (by norm_cast)).eventually (by simp)
private lemma contDiffAt_coordDeriv_of_le {n : ℕ} {k : ℕ} (i : Fin n) {f : Model n → ℝ}
    {x : Model n} (hf : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f x) :
    ContDiffAt ℝ (k : WithTop ℕ∞) (cderiv i f) x := by
  let ev : (Model n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (esg i 1)
  exact ev.contDiff.contDiffAt.comp x (hf.fderiv_right (m := k) (by norm_cast))
private lemma fd2_s {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    fderiv ℝ (fderiv ℝ f) x u v = fderiv ℝ (fderiv ℝ f) x v u := by
  have hlim : ∀ a b : E, Tendsto
      (fun h : ℝ => (f (x + h • a + h • b) - f (x + h • a) - f (x + h • b) + f x) / h ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fderiv ℝ (fderiv ℝ f) x b a)) := fun a b => by
    let F : E → ℝ := fun z => fderiv ℝ f z a
    let L : E →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ a).comp (fderiv ℝ (fderiv ℝ f) x)
    have hF : HasFDerivAt F L x := (ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp x
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hd_ev : ∀ᶠ z in nhds x, DifferentiableAt ℝ f z :=
      (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
    rcases Metric.mem_nhds_iff.mp hd_ev with ⟨r, hr, hball⟩
    refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε => ?_
    let M : ℝ := ‖a‖ + ‖b‖ + 1; have hM : 0 < M := by positivity
    have hlit := Asymptotics.isLittleO_iff.mp hF.isLittleO (c := ε / (3 * M)) (by positivity)
    rcases Metric.mem_nhds_iff.mp hlit with ⟨r₂, hr₂, hball₂⟩
    refine ⟨min r r₂ / M, div_pos (lt_min hr hr₂) hM, fun h hh_pos' hh_dist => ?_⟩
    have hh_pos'' : 0 < h := hh_pos'
    have hh_lt : h * M < min r r₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos''] at hh_dist; exact (lt_div_iff₀ hM).mp hh_dist
    have hnorm_le : ∀ {s c : ℝ}, 0 ≤ s → s ≤ h → 0 ≤ c → c ≤ h →
        ‖s • a + c • b‖ ≤ h * M := fun {s c} hs0 hsh hc0 hch => calc
      ‖s • a + c • b‖ ≤ ‖s • a‖ + ‖c • b‖ := norm_add_le _ _
      _ = s * ‖a‖ + c * ‖b‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs0, Real.norm_of_nonneg hc0]
      _ ≤ h * ‖a‖ + h * ‖b‖ := add_le_add (mul_le_mul_of_nonneg_right hsh (norm_nonneg a))
          (mul_le_mul_of_nonneg_right hch (norm_nonneg b))
      _ ≤ h * M := by dsimp only [M]; linarith
    let gh : ℝ → ℝ := fun s => f (x + (s • a + h • b)) - f (x + (s • a + (0 : ℝ) • b))
    have hgh_d : ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt gh
        (F (x + (s • a + h • b)) - F (x + (s • a + (0 : ℝ) • b))) s := fun s hs => by
      have hd1 : HasDerivAt (fun τ : ℝ => x + (τ • a + h • b)) a s := by
        simpa using (((hasDerivAt_id s).smul_const a).add_const (h • b)).const_add x
      have hd2 : HasDerivAt (fun τ : ℝ => x + (τ • a + (0 : ℝ) • b)) a s := by
        simpa using (((hasDerivAt_id s).smul_const a).add_const ((0 : ℝ) • b)).const_add x
      have hf1 := (hball (by
        rw [mem_ball_iff_norm, add_sub_cancel_left]
        exact ((hnorm_le hs.1 hs.2 hh_pos'.le le_rfl).trans_lt hh_lt).trans_le
          (min_le_left _ _))).hasFDerivAt
      have hf2 := (hball (by
        rw [mem_ball_iff_norm, add_sub_cancel_left]
        exact ((hnorm_le hs.1 hs.2 le_rfl hh_pos'.le).trans_lt hh_lt).trans_le
          (min_le_left _ _))).hasFDerivAt
      exact (hf1.comp_hasDerivAt s hd1).sub (hf2.comp_hasDerivAt s hd2)
    rcases exists_deriv_eq_slope gh hh_pos'
        (fun s hs => (hgh_d s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hgh_d s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt) with
      ⟨ξ, hξ, hξ_eq⟩
    rw [(hgh_d ξ ⟨hξ.1.le, hξ.2.le⟩).deriv, sub_zero, eq_div_iff hh_pos'.ne'] at hξ_eq
    have hnum : f (x + h • a + h • b) - f (x + h • a) - f (x + h • b) + f x = gh h - gh 0 := by
      simp only [gh, zero_smul, add_zero, zero_add, add_assoc]; ring1
    have herr : ∀ {c : ℝ}, 0 ≤ c → c ≤ h →
        |F (x + (ξ • a + c • b)) - F x - L (ξ • a + c • b)| ≤ ε / 3 * h := fun {c} hc0 hch => by
      have hle := hnorm_le hξ.1.le hξ.2.le hc0 hch
      have hb2 : ‖F (x + (ξ • a + c • b)) - F x - L ((x + (ξ • a + c • b)) - x)‖ ≤
          ε / (3 * M) * ‖(x + (ξ • a + c • b)) - x‖ :=
        hball₂ (show x + (ξ • a + c • b) ∈ ball x r₂ by
          rw [mem_ball_iff_norm, add_sub_cancel_left]
          exact (hle.trans_lt hh_lt).trans_le (min_le_right _ _))
      rw [norm_eq_abs, add_sub_cancel_left] at hb2
      have hdiv : ε / (3 * M) * (h * M) = ε / 3 * h := by field_simp
      exact hb2.trans ((mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq hdiv)
    have he1 := herr hh_pos''.le le_rfl; have he2 := herr le_rfl hh_pos''.le
    have hLd : L (ξ • a + h • b) - L (ξ • a + (0 : ℝ) • b) = h * fderiv ℝ (fderiv ℝ f) x b a := by
      simp only [map_add, map_smul, zero_smul, add_zero, add_sub_cancel_left, L, coe_comp,
        Function.comp_apply, apply_apply,
        smul_eq_mul]
    have hq : (f (x + h • a + h • b) - f (x + h • a) - f (x + h • b) + f x) / h ^ 2 -
        fderiv ℝ (fderiv ℝ f) x b a =
        ((F (x + (ξ • a + h • b)) - F x - L (ξ • a + h • b)) -
          (F (x + (ξ • a + (0 : ℝ) • b)) - F x - L (ξ • a + (0 : ℝ) • b))) / h := by
      rw [hnum, ← hξ_eq]; have := hh_pos''.ne'; field_simp; linarith [hLd]
    rw [Real.dist_eq, hq, abs_div, abs_of_pos hh_pos'', div_lt_iff₀ hh_pos'']
    have habs := (abs_sub (F (x + (ξ • a + h • b)) - F x - L (ξ • a + h • b))
      (F (x + (ξ • a + (0 : ℝ) • b)) - F x - L (ξ • a + (0 : ℝ) • b))).trans (add_le_add he1 he2)
    linarith [mul_pos hε hh_pos'']
  refine tendsto_nhds_unique (hlim v u) ((hlim u v).congr fun h => ?_)
  rw [show x + h • u + h • v = x + h • v + h • u by abel1]; ring1
private lemma coordDeriv_comm_c2 {n : ℕ} (i j : Fin n) {f : Model n → ℝ} {x : Model n}
    (hf : ContDiffAt ℝ 2 f x) :
    cderiv i (cderiv j f) x =
      cderiv j (cderiv i f) x := by
  have hcalc : ∀ a b : Fin n, cderiv a (cderiv b f) x =
      fderiv ℝ (fderiv ℝ f) x (esg a 1) (esg b 1) := by
    intro a b; let ev : (Model n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (esg b 1)
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hc : HasFDerivAt (cderiv b f) (ev.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      ev.hasFDerivAt.comp x hfd.hasFDerivAt
    rw [cd_fd a hc]; rfl
  rw [hcalc i j, hcalc j i]
  exact fd2_s hf _ _
private lemma coordDeriv_comm {n : ℕ} (i j : Fin n) {f : Model n → ℝ} {x : Model n}
    (hf : ContDiffAt ℝ ↑(⊤ : ℕ∞) f x) :
    cderiv i (cderiv j f) x = cderiv j (cderiv i f) x :=
  coordDeriv_comm_c2 i j (hf.of_le (by norm_cast))
private lemma rc_pb {n : ℕ} {F : Model n → Model n} {K : Model n → Matrix (Fin n) (Fin n) ℝ}
    {g h : ChartMetric n} {x₀ : Model n}
    (hF : ContDiffAt ℝ ↑(⊤ : ℕ∞) F x₀)
    (hK : ∀ a c, ContDiffAt ℝ ↑(⊤ : ℕ∞) (fun y => K y a c) x₀)
    (hh : ∀ p q, ContDiffAt ℝ ↑(⊤ : ℕ∞) (fun w => h w p q) (F x₀))
    (hh_inv_smooth : ∀ c d, ContDiffAt ℝ ↑(⊤ : ℕ∞) (fun w => ((h w)⁻¹) c d) (F x₀))
    (hh_symm : ∀ᶠ y in nhds x₀, ∀ p q, h (F y) p q = h (F y) q p)
    (hh_inv : ∀ᶠ y in nhds x₀, (h (F y))⁻¹ * h (F y) = 1)
    (hKJ : ∀ᶠ y in nhds x₀, K y * Matrix.of (fun p i => cderiv i (fun z => F z p) y) = 1 ∧
      Matrix.of (fun p i => cderiv i (fun z => F z p) y) * K y = 1)
    (hg : ∀ᶠ y in nhds x₀, ∀ i j, g y i j = ∑ p : Fin n, ∑ q : Fin n,
        cderiv i (fun z => F z p) y * h (F y) p q * cderiv j (fun z => F z q) y)
    (j k : Fin n) :
    ricci g x₀ j k = ∑ p : Fin n, ∑ q : Fin n, cderiv j (fun z => F z p) x₀ *
        cderiv k (fun z => F z q) x₀ * ricci h (F x₀) p q := by
  let J : Model n → Matrix (Fin n) (Fin n) ℝ := fun y p i => cderiv i (fun z => F z p) y
  let H : Model n → Fin n → Fin n → Fin n → ℝ := fun y c a b => cderiv a (fun z => J z c b) y
  have hFp : ∀ p, ContDiffAt ℝ ↑(⊤ : ℕ∞) (fun z => F z p) x₀ := fun p =>
    (epr p : Model n →L[ℝ] ℝ).contDiff.contDiffAt.comp x₀ hF
  have hJ_sm : ∀ p i, ContDiffAt ℝ ↑(⊤ : ℕ∞) (fun y => J y p i) x₀ :=
    fun p i => contDiffAt_coordDeriv i (hFp p)
  have hH_sm : ∀ c a b, ContDiffAt ℝ ↑(⊤ : ℕ∞) (fun y => H y c a b) x₀ :=
    fun c a b => contDiffAt_coordDeriv a (hJ_sm c b)
  have hF_ev : ∀ᶠ y in nhds x₀, ContDiffAt ℝ 3 F y := ev_c3 hF
  have hFp_ev : ∀ᶠ y in nhds x₀, ∀ p, ContDiffAt ℝ 3 (fun z => F z p) y := hF_ev.mono fun y hy p =>
      (epr p : Model n →L[ℝ] ℝ).contDiff.contDiffAt.comp y hy
  have hJ_ev : ∀ᶠ y in nhds x₀, ∀ p i, ContDiffAt ℝ 2 (fun z => J z p i) y :=
    hFp_ev.mono fun y hy p i => contDiffAt_coordDeriv_of_le (k := 2) i (by simpa using hy p)
  have hh_ev : ∀ᶠ y in nhds x₀, ∀ p q, ContDiffAt ℝ 3 (fun w => h w p q) (F y) :=
    Filter.eventually_all.mpr fun p => Filter.eventually_all.mpr fun q =>
      hF.continuousAt.eventually (ev_c3 (hh p q))
  have hchris_h_sm : ∀ c p q,
      ContDiffAt ℝ ↑(⊤ : ℕ∞) (fun w => christoffel h w c p q) (F x₀) := by
    intro c p q; unfold christoffel
    refine ContDiffAt.mul contDiffAt_const (ContDiffAt.sum fun d _ =>
      (hh_inv_smooth c d).mul (((contDiffAt_coordDeriv p (hh q d)).add
        (contDiffAt_coordDeriv q (hh p d))).sub (contDiffAt_coordDeriv d (hh p q))))
  have hginv_ev : ∀ᶠ y in nhds x₀, ∀ a b,
      ((g y)⁻¹) a b = ∑ c : Fin n, ∑ d : Fin n, K y a c * ((h (F y))⁻¹) c d * K y b d := by
    filter_upwards [hg, hh_inv, hKJ] with y hgy hhi ⟨hKJy, hJKy⟩
    let Ginv : Matrix (Fin n) (Fin n) ℝ := fun a b =>
      ∑ c, ∑ d, K y a c * ((h (F y))⁻¹) c d * K y b d
    have hmul : Ginv * g y = 1 := by
      ext a j'
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hJK_entry : ∀ q d, ∑ b, K y b d * J y q b = if q = d then 1 else 0 := fun q d => by
        have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M q d) hJKy
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] at this
        rw [← this]; exact sum_congr rfl fun b _ => mul_comm _ _
      have hhi_entry : ∀ c p, ∑ d, ((h (F y))⁻¹) c d * h (F y) d p = if c = p then 1 else 0 :=
        fun c p => by
          have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M c p) hhi
          simpa only [Matrix.mul_apply, Matrix.one_apply] using this
      have hKJ_entry : ∀ a' j0, ∑ c, K y a' c * J y c j0 = if a' = j0 then 1 else 0 :=
        fun a' j0 => by
          have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M a' j0) hKJy
          simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, J] using this
      calc ∑ b, Ginv a b * g y b j'
          = ∑ c, ∑ p, K y a c * J y p j' *
              ∑ d, ((h (F y))⁻¹) c d * (∑ q, h (F y) q p * ∑ b, K y b d * J y q b) := by
            simp only [Ginv, hgy]; simp_rw [sum_mul, mul_sum]; rw [sum_comm]
            refine sum_congr rfl fun c _ => ?_
            trans (∑ d, ∑ q, ∑ p, ∑ b,
              K y a c * J y p j' * (((h (F y))⁻¹) c d * (h (F y) q p * (K y b d * J y q b))))
            · rw [sum_comm]; refine sum_congr rfl fun d _ => ?_
              rw [sum_comm]; refine sum_congr rfl fun q _ => ?_
              rw [sum_comm]
              exact sum_congr rfl fun p _ => sum_congr rfl fun b _ => by
                dsimp only [J]; ring
            · trans (∑ d, ∑ p, ∑ q, ∑ b,
                K y a c * J y p j' * (((h (F y))⁻¹) c d * (h (F y) q p * (K y b d * J y q b))))
              · exact sum_congr rfl fun d _ => sum_comm
              · exact sum_comm
        _ = if a = j' then 1 else 0 := by
            have h1 : ∀ c p, (∑ d, ((h (F y))⁻¹) c d * ∑ q, h (F y) q p * ∑ b, K y b d * J y q b) =
                if c = p then 1 else 0 := fun c p => by
              simp only [hJK_entry, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte,
                hhi_entry]
            simp only [h1, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
            exact hKJ_entry a j'
    have hinv_eq : (g y)⁻¹ = Ginv := Matrix.inv_eq_left_inv hmul; intro a b; rw [hinv_eq]
  let Mterm : Model n → Fin n → Fin n → Fin n → ℝ := fun y c i' j' =>
    H y c i' j' + ∑ p, ∑ q, J y p i' * J y q j' * christoffel h (F y) c p q
  have hchris_ev : ∀ᶠ y in nhds x₀, ∀ a i' j',
      christoffel g y a i' j' = ∑ c, K y a c * Mterm y c i' j' := by
    filter_upwards [hg.eventually_nhds, hginv_ev, hh_symm, hh_inv, hKJ, hF_ev, hFp_ev, hJ_ev,
      hh_ev] with y hgy hginvy hhs hhi ⟨hKJy, hJKy⟩ hFy hFpy hJy hhy a i' j'
    have hH_sym : ∀ c u v, H y c u v = H y c v u :=
      fun c u v => coordDeriv_comm_c2 u v ((hFpy c).of_le (by norm_num))
    have hdg : ∀ u v b, cderiv u (fun z => g z v b) y =
        ∑ p, ∑ q, (H y p u v * h (F y) p q * J y q b + J y p v * h (F y) p q * H y q u b +
          ∑ r, J y r u * J y p v * J y q b *
            cderiv r (fun w => h w p q) (F y)) := by
      intro u v b
      have heq_g : (fun z => g z v b) =ᶠ[nhds y] fun z =>
          ∑ p, ∑ q, J z p v * h (F z) p q * J z q b := hgy.mono fun z hz => hz v b
      rw [cderiv_congr u heq_g]
      have hdJ : ∀ p s, DifferentiableAt ℝ (fun z => J z p s) y :=
        fun p s => (hJy p s).differentiableAt (by norm_num)
      have hdhF : ∀ p q, DifferentiableAt ℝ (fun z => h (F z) p q) y := fun p q =>
          ((hhy p q).differentiableAt (by norm_num)).comp y (hFy.differentiableAt (by norm_num))
      rw [cd_sm Finset.univ u (f := fun p z => ∑ q, J z p v * h (F z) p q * J z q b)
        fun p _ => DifferentiableAt.fun_sum fun q _ => ((hdJ p v).mul (hdhF p q)).mul (hdJ q b)]
      refine sum_congr rfl fun p _ => ?_
      rw [cd_sm Finset.univ u (f := fun q z => J z p v * h (F z) p q * J z q b)
        fun q _ => ((hdJ p v).mul (hdhF p q)).mul (hdJ q b)]
      refine sum_congr rfl fun q _ => ?_
      rw [cd_ml u (f := fun z => J z p v * h (F z) p q) (g := fun z => J z q b)
          ((hdJ p v).mul (hdhF p q)) (hdJ q b),
        cd_ml u (f := fun z => J z p v) (g := fun z => h (F z) p q) (hdJ p v) (hdhF p q),
        coordDeriv_comp u (hFy.differentiableAt (by norm_num))
          ((hhy p q).differentiableAt (by norm_num))]
      change (H y p u v * h (F y) p q +
          J y p v * ∑ r, J y r u * cderiv r (fun w => h w p q) (F y)) * J y q b +
        J y p v * h (F y) p q * H y q u b = _
      simp only [add_mul, mul_sum, sum_mul]
      rw [show H y p u v * h (F y) p q * J y q b +
          (∑ r, J y p v * (J y r u * cderiv r (fun w => h w p q) (F y)) * J y q b) +
          J y p v * h (F y) p q * H y q u b =
        (H y p u v * h (F y) p q * J y q b + J y p v * h (F y) p q * H y q u b) +
          ∑ r, J y p v * (J y r u * cderiv r (fun w => h w p q) (F y)) * J y q b
        by ring]
      congr 1
      exact sum_congr rfl fun r _ => by ring
    have hcomb3 : ∀ b, cderiv i' (fun z => g z j' b) y + cderiv j' (fun z => g z i' b) y -
        cderiv b (fun z => g z i' j') y =
        2 * (∑ p, ∑ q, H y p i' j' * h (F y) p q * J y q b) +
        ∑ p, ∑ q, ∑ r, J y r i' * J y p j' * J y q b * (cderiv r (fun w => h w p q) (F y) +
            cderiv p (fun w => h w r q) (F y) -
            cderiv q (fun w => h w r p) (F y)) := by
      intro b; rw [hdg i' j' b, hdg j' i' b, hdg b i' j']
      have hH1 : (∑ p, ∑ q, J y p j' * h (F y) p q * H y q i' b) =
          ∑ p, ∑ q, H y p b i' * h (F y) p q * J y q j' := by
        rw [sum_comm]; refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
        rw [hH_sym p i' b, hhs q p]; ring
      have hH2 : (∑ p, ∑ q, J y p i' * h (F y) p q * H y q j' b) =
          ∑ p, ∑ q, J y p i' * h (F y) p q * H y q b j' :=
        sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [hH_sym q j' b]
      have hH0 : (∑ p, ∑ q, H y p j' i' * h (F y) p q * J y q b) =
          ∑ p, ∑ q, H y p i' j' * h (F y) p q * J y q b :=
        sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [hH_sym p j' i']
      have hD2' : (∑ p, ∑ q, ∑ r, J y r j' * J y p i' * J y q b *
          cderiv r (fun w => h w p q) (F y)) =
          ∑ p, ∑ q, ∑ r, J y r i' * J y p j' * J y q b *
            cderiv p (fun w => h w r q) (F y) := by
        trans (∑ p, ∑ r, ∑ q, J y r j' * J y p i' * J y q b * cderiv r (fun w => h w p q) (F y))
        · exact sum_congr rfl fun p _ => sum_comm
        · rw [sum_comm]; refine sum_congr rfl fun p _ => ?_
          rw [sum_comm]; exact sum_congr rfl fun q _ => sum_congr rfl fun r _ => by ring
      have hD3 : (∑ p, ∑ q, ∑ r, J y r b * J y p i' * J y q j' *
          cderiv r (fun w => h w p q) (F y)) =
          ∑ p, ∑ q, ∑ r, J y r i' * J y p j' * J y q b *
            cderiv q (fun w => h w r p) (F y) := by
        rw [sum_comm]; refine sum_congr rfl fun p _ => ?_
        rw [sum_comm]; exact sum_congr rfl fun q _ => sum_congr rfl fun r _ => by ring
      simp only [sum_add_distrib, hH0, hH1, hH2, hD2', hD3, mul_sub, mul_add, sum_sub_distrib]; ring
    have hJK_e : ∀ q d, ∑ b, K y b d * J y q b = if q = d then 1 else 0 := fun q d => by
      have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M q d) hJKy
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] at this
      rw [← this]; exact sum_congr rfl fun b _ => mul_comm _ _
    have hhi_e : ∀ c p, ∑ d, ((h (F y))⁻¹) c d * h (F y) p d = if c = p then 1 else 0 :=
      fun c p => by
        have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M c p) hhi
        simp only [Matrix.mul_apply, Matrix.one_apply] at this
        rw [← this]; exact sum_congr rfl fun d _ => by rw [hhs p d]
    unfold christoffel; simp only [hginvy, hcomb3, mul_add, sum_add_distrib]
    have hpart1 : (1 / 2 : ℝ) * ∑ b, (∑ c, ∑ d, K y a c * ((h (F y))⁻¹) c d * K y b d) *
        (2 * ∑ p, ∑ q, H y p i' j' * h (F y) p q * J y q b) = ∑ c, K y a c * H y c i' j' := by
      have hstep : (∑ b, (∑ c, ∑ d, K y a c * ((h (F y))⁻¹) c d * K y b d) *
          (2 * ∑ p, ∑ q, H y p i' j' * h (F y) p q * J y q b)) =
          2 * ∑ c, K y a c * ∑ p, H y p i' j' *
            ∑ d, ((h (F y))⁻¹) c d * ∑ q, h (F y) p q * ∑ b, K y b d * J y q b := by
        rw [mul_sum]; simp_rw [sum_mul, mul_sum]; rw [sum_comm]; refine sum_congr rfl fun c _ => ?_
        calc _ = ∑ d, ∑ p, ∑ q, ∑ b,
              2 * (K y a c * (H y p i' j' * (((h (F y))⁻¹) c d *
                (h (F y) p q * (K y b d * J y q b))))) := by
              rw [sum_comm]; refine sum_congr rfl fun d _ => ?_
              rw [sum_comm]; refine sum_congr rfl fun p _ => ?_
              rw [sum_comm]; exact sum_congr rfl fun q _ => sum_congr rfl fun b _ => by ring
          _ = _ := sum_comm
      rw [hstep]
      simp only [hJK_e, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, hhi_e,
        sum_ite_eq]
      ring
    have hpart2 : (1 / 2 : ℝ) * ∑ b, (∑ c, ∑ d, K y a c * ((h (F y))⁻¹) c d * K y b d) *
        (∑ p, ∑ q, ∑ r, J y r i' * J y p j' * J y q b * (cderiv r (fun w => h w p q) (F y) +
            cderiv p (fun w => h w r q) (F y) -
            cderiv q (fun w => h w r p) (F y))) =
        ∑ c, K y a c * ∑ r, ∑ p, J y r i' * J y p j' * ((1 / 2 : ℝ) * ∑ d, ((h (F y))⁻¹) c d *
            (cderiv r (fun w => h w p d) (F y) + cderiv p (fun w => h w r d) (F y) -
              cderiv d (fun w => h w r p) (F y))) := by
      have hstep : (∑ b, (∑ c, ∑ d, K y a c * ((h (F y))⁻¹) c d * K y b d) *
          (∑ p, ∑ q, ∑ r, J y r i' * J y p j' * J y q b * (cderiv r (fun w => h w p q) (F y) +
              cderiv p (fun w => h w r q) (F y) -
              cderiv q (fun w => h w r p) (F y)))) =
          ∑ c, K y a c * ∑ r, ∑ p, J y r i' * J y p j' * ∑ d, ((h (F y))⁻¹) c d * ∑ q,
              (cderiv r (fun w => h w p q) (F y) + cderiv p (fun w => h w r q) (F y) -
                cderiv q (fun w => h w r p) (F y)) *
              ∑ b, K y b d * J y q b := by
        simp_rw [sum_mul, mul_sum]; rw [sum_comm]; refine sum_congr rfl fun c _ => ?_
        calc _ = ∑ d, ∑ p, ∑ q, ∑ r, ∑ b,
              K y a c * (J y r i' * J y p j' * (((h (F y))⁻¹) c d *
                ((cderiv r (fun w => h w p q) (F y) + cderiv p (fun w => h w r q) (F y) -
                  cderiv q (fun w => h w r p) (F y)) * (K y b d * J y q b)))) := by
              rw [sum_comm]; refine sum_congr rfl fun d _ => ?_
              rw [sum_comm]; refine sum_congr rfl fun p _ => ?_
              rw [sum_comm]; refine sum_congr rfl fun q _ => ?_
              rw [sum_comm]
              exact sum_congr rfl fun r _ => sum_congr rfl fun b _ => by
                dsimp only [J]; ring
          _ = ∑ d, ∑ p, ∑ r, ∑ q, ∑ b, K y a c * (J y r i' * J y p j' * (((h (F y))⁻¹) c d *
                ((cderiv r (fun w => h w p q) (F y) + cderiv p (fun w => h w r q) (F y) -
                  cderiv q (fun w => h w r p) (F y)) * (K y b d * J y q b)))) :=
              sum_congr rfl fun d _ => sum_congr rfl fun p _ => sum_comm
          _ = _ := by
              trans (∑ p, ∑ r, ∑ d, ∑ q, ∑ b, K y a c * (J y r i' * J y p j' * (((h (F y))⁻¹) c d *
                  ((cderiv r (fun w => h w p q) (F y) + cderiv p (fun w => h w r q) (F y) -
                    cderiv q (fun w => h w r p) (F y)) * (K y b d * J y q b)))))
              · rw [sum_comm]; exact sum_congr rfl fun p _ => sum_comm
              · exact sum_comm
      rw [hstep]; simp only [hJK_e, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
      rw [mul_sum]; refine sum_congr rfl fun c _ => ?_
      simp only [mul_sum]; exact sum_congr rfl fun r _ => sum_congr rfl fun p _ =>
        sum_congr rfl fun d _ => by ring1
    rw [hpart1, hpart2, ← sum_add_distrib]; refine sum_congr rfl fun c _ => ?_
    simp only [Mterm, mul_add, christoffel]
  have hdK : ∀ u a e, cderiv u (fun y => K y a e) x₀ =
      -∑ c, ∑ d, K x₀ a c * H x₀ c u d * K x₀ d e := by
    intro u a e
    have hprod_id : ∀ d, (fun y => ∑ c, K y a c * J y c d) =ᶠ[nhds x₀]
        fun _ => if a = d then (1 : ℝ) else 0 := fun d =>
      hKJ.mono fun y hy => by
        simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, J] using
          congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M a d) hy.1
    have hd_zero : ∀ d, (∑ c, cderiv u (fun y => K y a c) x₀ * J x₀ c d) =
        -∑ c, K x₀ a c * H x₀ c u d := fun d => by
      have h0 : cderiv u (fun y => ∑ c, K y a c * J y c d) x₀ = 0 := by
        rw [cderiv_congr u (hprod_id d)]; unfold cderiv coordinateDerivative; simp
      rw [cd_sm Finset.univ u (f := fun c y => K y a c * J y c d) fun c _ =>
        ((hK a c).differentiableAt (by simp)).mul ((hJ_sm c d).differentiableAt (by simp))] at h0
      have hsplit : (∑ c, cderiv u (fun y => K y a c * J y c d) x₀) =
          (∑ c, cderiv u (fun y => K y a c) x₀ * J x₀ c d) +
          (∑ c, K x₀ a c * H x₀ c u d) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun c _ =>
          cd_ml u ((hK a c).differentiableAt (by simp)) ((hJ_sm c d).differentiableAt (by simp))
      linarith
    have hJK0 : ∀ c e', ∑ d, J x₀ c d * K x₀ d e' = if c = e' then 1 else 0 := fun c e' => by
      simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, J] using
        congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M c e') hKJ.self_of_nhds.2
    calc cderiv u (fun y => K y a e) x₀
        = ∑ c, cderiv u (fun y => K y a c) x₀ * ∑ d, J x₀ c d * K x₀ d e := by
          simp only [hJK0, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
      _ = ∑ d, (∑ c, cderiv u (fun y => K y a c) x₀ * J x₀ c d) * K x₀ d e := by
          simp only [mul_sum, sum_mul, mul_assoc]; exact sum_comm
      _ = -∑ c, ∑ d, K x₀ a c * H x₀ c u d * K x₀ d e := by
          simp only [hd_zero, neg_mul, Finset.sum_neg_distrib, sum_mul]; congr 1; exact sum_comm
  have hM_diff : ∀ c u v, DifferentiableAt ℝ (fun y => Mterm y c u v) x₀ := fun c u v =>
    ((hH_sm c u v).differentiableAt (by simp)).add
      (DifferentiableAt.fun_sum fun p _ => DifferentiableAt.fun_sum fun q _ =>
        (((hJ_sm p u).differentiableAt (by simp)).mul
          ((hJ_sm q v).differentiableAt (by simp))).mul
          (((hchris_h_sm c p q).differentiableAt (by simp)).comp x₀
            (hF.differentiableAt (by simp))))
  have hhalf : ∀ a u v w0, cderiv u (fun y => christoffel g y a v w0) x₀ +
        ∑ b, christoffel g x₀ a u b * christoffel g x₀ b v w0 =
      ∑ c, K x₀ a c * (cderiv u (fun y => H y c v w0) x₀ +
          (∑ p, ∑ q, H x₀ p u v * J x₀ q w0 * christoffel h (F x₀) c p q) +
          (∑ p, ∑ q, J x₀ p v * H x₀ q u w0 * christoffel h (F x₀) c p q) +
          (∑ r, ∑ s, J x₀ r u * H x₀ s v w0 * christoffel h (F x₀) c r s) +
          ∑ r, ∑ p, ∑ q, J x₀ r u * J x₀ p v * J x₀ q w0 *
            (cderiv r (fun z => christoffel h z c p q) (F x₀) +
              ∑ s, christoffel h (F x₀) c r s * christoffel h (F x₀) s p q)) := by
    intro a u v w0; have hch0 := hchris_ev.self_of_nhds
    have hJK0 : ∀ s d, ∑ b, J x₀ s b * K x₀ b d = if s = d then 1 else 0 := fun s d => by
      simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, J] using
        congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M s d) hKJ.self_of_nhds.2
    rw [cderiv_congr u (hchris_ev.mono fun y hy => hy a v w0),
      cd_sm Finset.univ u (f := fun c y => K y a c * Mterm y c v w0) fun c _ =>
        ((hK a c).differentiableAt (by simp)).mul (hM_diff c v w0)]
    have h1 : (∑ c, cderiv u (fun y => K y a c * Mterm y c v w0) x₀) =
        -(∑ c, ∑ d, ∑ e, K x₀ a c * H x₀ c u d * K x₀ d e * Mterm x₀ e v w0) +
        ∑ c, K x₀ a c * cderiv u (fun y => Mterm y c v w0) x₀ := by
      trans (∑ c, (-(∑ c', ∑ d, K x₀ a c' * H x₀ c' u d * K x₀ d c) * Mterm x₀ c v w0 +
        K x₀ a c * cderiv u (fun y => Mterm y c v w0) x₀))
      · refine sum_congr rfl fun c _ => ?_
        rw [cd_ml u ((hK a c).differentiableAt (by simp)) (hM_diff c v w0), hdK]
      · rw [sum_add_distrib]; congr 1; simp only [neg_mul, Finset.sum_neg_distrib, sum_mul]; congr 1
        rw [sum_comm]; exact sum_congr rfl fun c' _ => sum_comm
    have h2 : (∑ b, christoffel g x₀ a u b * christoffel g x₀ b v w0) =
        (∑ c, ∑ d, ∑ e, K x₀ a c * H x₀ c u d * K x₀ d e * Mterm x₀ e v w0) +
        ∑ c, K x₀ a c * ∑ r, ∑ s, J x₀ r u * christoffel h (F x₀) c r s * Mterm x₀ s v w0 := by
      simp only [hch0]
      have hsplit : (∑ b, (∑ c, K x₀ a c * Mterm x₀ c u b) * (∑ e, K x₀ b e * Mterm x₀ e v w0)) =
          (∑ c, ∑ b, ∑ e, K x₀ a c * H x₀ c u b * K x₀ b e * Mterm x₀ e v w0) +
          ∑ c, K x₀ a c * ∑ r, ∑ s, J x₀ r u * christoffel h (F x₀) c r s *
            ∑ e, Mterm x₀ e v w0 * ∑ b, J x₀ s b * K x₀ b e := by
        have hsplit1 : ∀ b, (∑ c, K x₀ a c * Mterm x₀ c u b) * (∑ e, K x₀ b e * Mterm x₀ e v w0) =
            (∑ c, K x₀ a c * H x₀ c u b) * (∑ e, K x₀ b e * Mterm x₀ e v w0) +
            (∑ c, K x₀ a c * ∑ r, ∑ s, J x₀ r u * J x₀ s b * christoffel h (F x₀) c r s) *
              (∑ e, K x₀ b e * Mterm x₀ e v w0) := fun b => by
          rw [← add_mul, ← sum_add_distrib]
          congr 1; exact sum_congr rfl fun c _ => by simp only [Mterm, mul_add]
        simp only [hsplit1, sum_add_distrib]; congr 1
        · simp_rw [sum_mul, mul_sum]; rw [sum_comm]
          exact sum_congr rfl fun c _ => sum_congr rfl fun b _ =>
            sum_congr rfl fun e _ => by ring
        · simp only [sum_mul, mul_sum]
          trans (∑ c, ∑ r, ∑ s, ∑ e, ∑ b, K x₀ a c * (J x₀ r u * christoffel h (F x₀) c r s *
              (Mterm x₀ e v w0 * (J x₀ s b * K x₀ b e))))
          · have hp3 : ∀ (f : Fin n → Fin n → Fin n → ℝ),
                (∑ x, ∑ y, ∑ z, f x y z) = ∑ z, ∑ x, ∑ y, f x y z := fun _ =>
              (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
            rw [hp3]; refine sum_congr rfl fun c _ => ?_
            rw [hp3]; refine sum_congr rfl fun r _ => ?_
            rw [hp3]; refine sum_congr rfl fun s _ => ?_
            rw [sum_comm]; exact sum_congr rfl fun e _ => sum_congr rfl fun b _ => by ring
          · rfl
      rw [hsplit]; simp only [hJK0, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    rw [h1, h2]; have hadd_cancel : ∀ X Y Z : ℝ, (-X + Y) + (X + Z) = Y + Z := fun _ _ _ => by ring
    rw [hadd_cancel, ← sum_add_distrib]; refine sum_congr rfl fun c _ => ?_
    rw [← mul_add]; congr 1
    have hdM : cderiv u (fun y => Mterm y c v w0) x₀ = cderiv u (fun y => H y c v w0) x₀ +
        (∑ p, ∑ q, H x₀ p u v * J x₀ q w0 * christoffel h (F x₀) c p q) +
        (∑ p, ∑ q, J x₀ p v * H x₀ q u w0 * christoffel h (F x₀) c p q) +
        ∑ r, ∑ p, ∑ q, J x₀ r u * J x₀ p v * J x₀ q w0 *
          cderiv r (fun z => christoffel h z c p q) (F x₀) := by
      have hdJ : ∀ p s, DifferentiableAt ℝ (fun y => J y p s) x₀ :=
        fun p s => (hJ_sm p s).differentiableAt (by simp)
      have hdC : ∀ p q, DifferentiableAt ℝ (fun y => christoffel h (F y) c p q) x₀ :=
        fun p q => ((hchris_h_sm c p q).differentiableAt (by simp)).comp x₀
          (hF.differentiableAt (by simp))
      change cderiv u (fun y => H y c v w0 +
        ∑ p, ∑ q, J y p v * J y q w0 * christoffel h (F y) c p q) x₀ = _
      rw [cd_ad u (f := fun y => H y c v w0)
        (g := fun y => ∑ p, ∑ q, J y p v * J y q w0 * christoffel h (F y) c p q)
        ((hH_sm c v w0).differentiableAt (by simp))
        (DifferentiableAt.fun_sum fun p _ => DifferentiableAt.fun_sum fun q _ =>
          ((hdJ p v).mul (hdJ q w0)).mul (hdC p q)),
        cd_sm Finset.univ u (f := fun p y => ∑ q, J y p v * J y q w0 * christoffel h (F y) c p q)
          fun p _ => DifferentiableAt.fun_sum fun q _ =>
            ((hdJ p v).mul (hdJ q w0)).mul (hdC p q)]
      have hinner : (∑ p, cderiv u
          (fun y => ∑ q, J y p v * J y q w0 * christoffel h (F y) c p q) x₀) =
          (∑ p, ∑ q, H x₀ p u v * J x₀ q w0 * christoffel h (F x₀) c p q) +
          (∑ p, ∑ q, J x₀ p v * H x₀ q u w0 * christoffel h (F x₀) c p q) +
          ∑ p, ∑ q, ∑ r, J x₀ r u * J x₀ p v * J x₀ q w0 *
            cderiv r (fun z => christoffel h z c p q) (F x₀) := by
        simp only [← sum_add_distrib]; refine sum_congr rfl fun p _ => ?_
        rw [cd_sm Finset.univ u (f := fun q y => J y p v * J y q w0 * christoffel h (F y) c p q)
          fun q _ => ((hdJ p v).mul (hdJ q w0)).mul (hdC p q)]
        refine sum_congr rfl fun q _ => ?_
        rw [cd_ml u (f := fun y => J y p v * J y q w0)
            (g := fun y => christoffel h (F y) c p q) ((hdJ p v).mul (hdJ q w0)) (hdC p q),
          cd_ml u (f := fun y => J y p v) (g := fun y => J y q w0) (hdJ p v) (hdJ q w0),
          coordDeriv_comp u (hF.differentiableAt (by simp))
            ((hchris_h_sm c p q).differentiableAt (by simp))]
        change (H x₀ p u v * J x₀ q w0 + J x₀ p v * H x₀ q u w0) * christoffel h (F x₀) c p q +
          J x₀ p v * J x₀ q w0 *
            ∑ r, J x₀ r u * cderiv r (fun z => christoffel h z c p q) (F x₀) = _
        rw [add_mul, mul_sum]; congr 1
        exact sum_congr rfl fun r _ => by ring
      have hswap : (∑ p, ∑ q, ∑ r, J x₀ r u * J x₀ p v * J x₀ q w0 *
          cderiv r (fun z => christoffel h z c p q) (F x₀)) =
          ∑ r, ∑ p, ∑ q, J x₀ r u * J x₀ p v * J x₀ q w0 *
            cderiv r (fun z => christoffel h z c p q) (F x₀) := by
        trans (∑ p, ∑ r, ∑ q, J x₀ r u * J x₀ p v * J x₀ q w0 *
          cderiv r (fun z => christoffel h z c p q) (F x₀))
        · exact sum_congr rfl fun p _ => sum_comm
        · exact sum_comm
      rw [hinner, hswap]; ring
    have hMexp : (∑ r, ∑ s, J x₀ r u * christoffel h (F x₀) c r s * Mterm x₀ s v w0) =
        (∑ r, ∑ s, J x₀ r u * H x₀ s v w0 * christoffel h (F x₀) c r s) +
        ∑ r, ∑ p, ∑ q, J x₀ r u * J x₀ p v * J x₀ q w0 *
          ∑ s, christoffel h (F x₀) c r s * christoffel h (F x₀) s p q := by
      simp only [Mterm, mul_add, sum_add_distrib]; congr 1
      · exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring
      · refine sum_congr rfl fun r _ => ?_
        simp only [mul_sum]
        calc _ = ∑ p, ∑ s, ∑ q, J x₀ r u * J x₀ p v * J x₀ q w0 *
              (christoffel h (F x₀) c r s * christoffel h (F x₀) s p q) := by
              rw [sum_comm]
              exact sum_congr rfl fun p _ => sum_congr rfl fun s _ =>
                sum_congr rfl fun q _ => by ring
          _ = _ := sum_congr rfl fun p _ => sum_comm
    rw [hdM, hMexp]; simp only [mul_add, sum_add_distrib]; ring
  have hcurv : ∀ a i', curvature g x₀ a i' j k =
      ∑ c, K x₀ a c * ∑ r, ∑ p, ∑ q, J x₀ r i' * J x₀ p j * J x₀ q k *
        curvature h (F x₀) c r p q := by
    intro a i'
    have heq : curvature g x₀ a i' j k = (cderiv i' (fun y => christoffel g y a j k) x₀ +
          ∑ b, christoffel g x₀ a i' b * christoffel g x₀ b j k) -
        (cderiv j (fun y => christoffel g y a i' k) x₀ +
          ∑ b, christoffel g x₀ a j b * christoffel g x₀ b i' k) := by
      unfold curvature; simp only [sum_sub_distrib]; ring
    rw [heq, hhalf a i' j k, hhalf a j i' k, ← sum_sub_distrib]; refine sum_congr rfl fun c _ => ?_
    rw [← mul_sub]; congr 1
    have hH3 : cderiv i' (fun y => H y c j k) x₀ = cderiv j (fun y => H y c i' k) x₀ :=
      coordDeriv_comm i' j (hJ_sm c k)
    have hH12 : (∑ p, ∑ q, H x₀ p i' j * J x₀ q k * christoffel h (F x₀) c p q) =
        ∑ p, ∑ q, H x₀ p j i' * J x₀ q k * christoffel h (F x₀) c p q :=
      sum_congr rfl fun p _ => sum_congr rfl fun q _ => by
        dsimp only [H, J]; rw [coordDeriv_comm i' j (hFp p)]
    have hswap_rp : (∑ r, ∑ p, ∑ q, J x₀ r j * J x₀ p i' * J x₀ q k *
        (cderiv r (fun z => christoffel h z c p q) (F x₀) +
          ∑ s, christoffel h (F x₀) c r s * christoffel h (F x₀) s p q)) =
        ∑ r, ∑ p, ∑ q, J x₀ r i' * J x₀ p j * J x₀ q k *
          (cderiv p (fun z => christoffel h z c r q) (F x₀) +
            ∑ s, christoffel h (F x₀) c p s * christoffel h (F x₀) s r q) := by
      rw [sum_comm]
      exact sum_congr rfl fun r _ => sum_congr rfl fun p _ =>
        sum_congr rfl fun q _ => by ring
    rw [hH3, hH12, hswap_rp]
    have hsub_eq : ∀ (A B C D E F' : ℝ),
        (A + B + C + D + E) - (A + B + D + C + F') = E - F' := fun _ _ _ _ _ _ => by ring
    rw [hsub_eq, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ => by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun p _ => by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun q _ => by
          rw [← mul_sub]; congr 1; unfold curvature; simp only [sum_sub_distrib]; ring
  have hJK0 : ∀ r c, ∑ a, K x₀ a c * J x₀ r a = if r = c then 1 else 0 := fun r c => by
    have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M r c) hKJ.self_of_nhds.2
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] at this
    rw [← this]; exact sum_congr rfl fun a _ => mul_comm _ _
  unfold ricci; simp only [hcurv]
  calc (∑ a, ∑ c, K x₀ a c * ∑ r, ∑ p, ∑ q, J x₀ r a * J x₀ p j * J x₀ q k *
          curvature h (F x₀) c r p q)
      = ∑ p, ∑ q, J x₀ p j * J x₀ q k *
          ∑ c, ∑ r, curvature h (F x₀) c r p q * ∑ a, K x₀ a c * J x₀ r a := by
        simp only [mul_sum]
        trans (∑ c, ∑ r, ∑ p, ∑ q, ∑ a,
          J x₀ p j * J x₀ q k * (curvature h (F x₀) c r p q * (K x₀ a c * J x₀ r a)))
        · rw [sum_comm]; refine sum_congr rfl fun c _ => ?_
          rw [sum_comm]; refine sum_congr rfl fun r _ => ?_
          rw [sum_comm]; refine sum_congr rfl fun p _ => ?_
          rw [sum_comm]; exact sum_congr rfl fun q _ => sum_congr rfl fun a _ => by ring
        · trans (∑ p, ∑ c, ∑ r, ∑ q, ∑ a,
            J x₀ p j * J x₀ q k * (curvature h (F x₀) c r p q * (K x₀ a c * J x₀ r a)))
          · calc _ = ∑ c, ∑ p, ∑ r, ∑ q, ∑ a,
                  J x₀ p j * J x₀ q k * (curvature h (F x₀) c r p q * (K x₀ a c * J x₀ r a)) :=
                  sum_congr rfl fun c _ => sum_comm
              _ = _ := sum_comm
          · refine sum_congr rfl fun p _ => ?_
            trans (∑ q, ∑ c, ∑ r, ∑ a,
              J x₀ p j * J x₀ q k * (curvature h (F x₀) c r p q * (K x₀ a c * J x₀ r a)))
            · calc _ = ∑ c, ∑ q, ∑ r, ∑ a,
                    J x₀ p j * J x₀ q k * (curvature h (F x₀) c r p q * (K x₀ a c * J x₀ r a)) :=
                    sum_congr rfl fun c _ => sum_comm
                _ = _ := sum_comm
            · rfl
    _ = ∑ p, ∑ q, J x₀ p j * J x₀ q k * ∑ c, curvature h (F x₀) c c p q := by
        simp only [hJK0, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
private lemma i_ric (m : ℕ) (s t : Time) (e : Mf m ≃ₜ Mf m) (he : ContMDiff I6 I6 ↑(⊤ : ℕ∞) e)
    (hesym : ContMDiff I6 I6 ↑(⊤ : ℕ∞) e.symm)
    (hiso : ∀ p v w, (gFm m s).inner p v w = (gFm m t).inner (e p) (mfderiv I6 I6 e p v)
      (mfderiv I6 I6 e p w))
    (p : Mf m) :
    let ep := chartAt (Model 6) p; let eq := chartAt (Model 6) (e p); let x₀ := ep p
    let y₀ := eq (e p); let F : Model 6 → Model 6 := fun x => eq (e (ep.symm x))
    let L : Model 6 →L[ℝ] Model 6 := fderiv ℝ F x₀; let gs := chartMetric (gFm m s) p x₀
    let gt := chartMetric (gFm m t) (e p) y₀; let rs := ricci (chartMetric (gFm m s) p) x₀
    let rt := ricci (chartMetric (gFm m t) (e p)) y₀
    Function.Bijective L ∧
    (∀ u v : Model 6, (∑ i, ∑ j, u i * gs i j * v j) = ∑ i, ∑ j, (L u) i * gt i j * (L v) j) ∧
    (∀ u v : Model 6, (∑ i, ∑ j, u i * rs i j * v j) =
      ∑ i, ∑ j, (L u) i * rt i j * (L v) j) := by
  intro ep eq x₀ y₀ F L gs gt rs rt; let G : Model 6 → Model 6 := fun y => ep (e.symm (eq.symm y))
  have hx₀ : x₀ ∈ ep.target := ep.map_source (mem_chart_source _ p)
  have hy₀ : y₀ ∈ eq.target := eq.map_source (mem_chart_source _ (e p))
  have hFx₀ : F x₀ = y₀ := by simp only [F, x₀, y₀, ep.left_inv (mem_chart_source _ p)]
  have hGy₀ : G y₀ = x₀ := by
    simp only [G, x₀, y₀, eq.left_inv (mem_chart_source _ (e p)), e.symm_apply_apply]
  have hF_sm : ContDiffAt ℝ ↑(⊤ : ℕ∞) F x₀ := by
    have h1 := (contMDiffOn_chart_symm (I := I6)
      (n := ↑(⊤ : ℕ∞)) (x := p)).contMDiffAt (ep.open_target.mem_nhds hx₀)
    have h2 : ContMDiffAt I6 I6 ↑(⊤ : ℕ∞) e (ep.symm x₀) := he.contMDiffAt
    have h3 : ContMDiffAt I6 I6 ↑(⊤ : ℕ∞) eq (e (ep.symm x₀)) := (contMDiffOn_chart (I := I6)
        (n := ↑(⊤ : ℕ∞)) (x := e p)).contMDiffAt
        (eq.open_source.mem_nhds (by
          rw [show ep.symm x₀ = p from ep.left_inv (mem_chart_source _ p)]
          exact mem_chart_source _ (e p)))
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp x₀ (h2.comp x₀ h1))
  have hG_sm : ContDiffAt ℝ ↑(⊤ : ℕ∞) G y₀ := by
    have h1 := (contMDiffOn_chart_symm (I := I6)
      (n := ↑(⊤ : ℕ∞)) (x := e p)).contMDiffAt (eq.open_target.mem_nhds hy₀)
    have h2 : ContMDiffAt I6 I6 ↑(⊤ : ℕ∞) e.symm (eq.symm y₀) := hesym.contMDiffAt
    have h3 : ContMDiffAt I6 I6 ↑(⊤ : ℕ∞) ep (e.symm (eq.symm y₀)) := (contMDiffOn_chart (I := I6)
        (n := ↑(⊤ : ℕ∞)) (x := p)).contMDiffAt
        (ep.open_source.mem_nhds (by
          rw [show eq.symm y₀ = e p from eq.left_inv (mem_chart_source _ (e p)), e.symm_apply_apply]
          exact mem_chart_source _ p))
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp y₀ (h2.comp y₀ h1))
  have hU_mem : ep.target ∩ (fun x => e (ep.symm x)) ⁻¹' eq.source ∈ nhds x₀ := by
    have hopen : IsOpen (ep.target ∩ (fun x => e (ep.symm x)) ⁻¹' eq.source) :=
      (e.continuous.comp_continuousOn ep.symm.continuousOn).isOpen_inter_preimage
        ep.open_target eq.open_source
    refine hopen.mem_nhds ⟨hx₀, ?_⟩
    simp only [Set.mem_preimage, x₀, ep.left_inv (mem_chart_source _ p)]
    exact mem_chart_source _ (e p)
  have hV_mem : eq.target ∩ (fun y => e.symm (eq.symm y)) ⁻¹' ep.source ∈ nhds y₀ := by
    have hopen : IsOpen (eq.target ∩ (fun y => e.symm (eq.symm y)) ⁻¹' ep.source) :=
      (e.symm.continuous.comp_continuousOn eq.symm.continuousOn).isOpen_inter_preimage
        eq.open_target ep.open_source
    refine hopen.mem_nhds ⟨hy₀, ?_⟩
    simp only [Set.mem_preimage, y₀, eq.left_inv (mem_chart_source _ (e p)), e.symm_apply_apply]
    exact mem_chart_source _ p
  have hGF : ∀ᶠ x in nhds x₀, G (F x) = x := by
    filter_upwards [hU_mem] with x ⟨hxt, hxe⟩
    simp only [F, G, eq.left_inv hxe, e.symm_apply_apply, ep.right_inv hxt]
  have hFG : ∀ᶠ w in nhds y₀, F (G w) = w := by
    filter_upwards [hV_mem] with w ⟨hwt, hwe⟩
    simp only [F, G, ep.left_inv hwe, e.apply_symm_apply, eq.right_inv hwt]
  let K : Model 6 → Matrix (Fin 6) (Fin 6) ℝ := fun x a c => cderiv c (fun w => G w a) (F x)
  have hK_sm : ∀ a c, ContDiffAt ℝ ↑(⊤ : ℕ∞) (fun x => K x a c) x₀ := fun a c => by
    have hGa : ContDiffAt ℝ ↑(⊤ : ℕ∞) (fun w => G w a) (F x₀) :=
      (epr a).contDiff.contDiffAt.comp (F x₀) (hFx₀.symm ▸ hG_sm)
    exact (contDiffAt_coordDeriv c hGa).comp x₀ hF_sm
  have hKJ : ∀ᶠ x in nhds x₀, K x * Matrix.of (fun r i => cderiv i (fun z => F z r) x) = 1 ∧
      Matrix.of (fun r i => cderiv i (fun z => F z r) x) * K x = 1 := by
    have hG_ev : ∀ᶠ x in nhds x₀, ContDiffAt ℝ 3 G (F x) :=
      hF_sm.continuousAt.eventually (ev_c3 (hFx₀.symm ▸ hG_sm))
    have hFG_ev : ∀ᶠ x in nhds x₀, F ∘ G =ᶠ[nhds (F x)] id := hF_sm.continuousAt.eventually
        ((show F ∘ G =ᶠ[nhds (F x₀)] id from hFx₀.symm ▸ hFG).eventually_nhds)
    have hGF_ev : ∀ᶠ x in nhds x₀, G ∘ F =ᶠ[nhds x] id :=
      (show G ∘ F =ᶠ[nhds x₀] id from hGF).eventually_nhds
    filter_upwards [ev_c3 hF_sm, hG_ev, hGF_ev, hFG_ev] with x hFx hGx hGFx hFGx
    have hdF : DifferentiableAt ℝ F x := hFx.differentiableAt (by norm_num)
    have hdG : DifferentiableAt ℝ G (F x) := hGx.differentiableAt (by norm_num)
    have h1 : (fderiv ℝ G (F x)).comp (fderiv ℝ F x) = ContinuousLinearMap.id ℝ (Model 6) := by
      have hc : HasFDerivAt (G ∘ F) ((fderiv ℝ G (F x)).comp (fderiv ℝ F x)) x :=
        hdG.hasFDerivAt.comp x hdF.hasFDerivAt
      rw [← hc.fderiv, EventuallyEq.fderiv_eq hGFx, fderiv_id]
    have h2 : (fderiv ℝ F x).comp (fderiv ℝ G (F x)) = ContinuousLinearMap.id ℝ (Model 6) := by
      have hGF0 : G (F x) = x := EventuallyEq.eq_of_nhds hGFx
      have hFx' : DifferentiableAt ℝ F (G (F x)) := hGF0.symm ▸ hdF
      have hc : HasFDerivAt (F ∘ G) ((fderiv ℝ F (G (F x))).comp (fderiv ℝ G (F x))) (F x) :=
        hFx'.hasFDerivAt.comp (F x) hdG.hasFDerivAt
      have heq := hc.fderiv.symm.trans ((EventuallyEq.fderiv_eq hFGx).trans fderiv_id)
      rwa [hGF0] at heq
    have hmat : ∀ (A B : Model 6 →L[ℝ] Model 6), A.comp B = ContinuousLinearMap.id ℝ (Model 6) →
        ∀ a b : Fin 6, (∑ c : Fin 6, (A (esg c 1)) a *
          (B (esg b 1)) c) = if a = b then 1 else 0 := by
      intro A B hAB a b; have happ := congrArg (fun M : Model 6 →L[ℝ] Model 6 => M (esg b 1) a) hAB
      simp only [coe_comp, Function.comp_apply, ContinuousLinearMap.id_apply, es6] at happ
      rw [← happ]
      have hsum : A (B (esg b 1)) =
          ∑ c : Fin 6, (B (esg b 1) c) • A (esg c 1) := by
        refine (congrArg A (piLp_eq_sum_single (B (esg b 1)))).trans ?_
        rw [map_sum]; exact sum_congr rfl fun c _ => map_smul A _ _
      rw [hsum, WithLp.ofLp_sum, Finset.sum_apply]
      exact sum_congr rfl fun c _ => by rw [PiLp.smul_apply, smul_eq_mul, mul_comm]
    have hcd_eq : ∀ (g0 : Model 6 → Model 6) (z : Model 6), DifferentiableAt ℝ g0 z →
        ∀ a c : Fin 6, cderiv c (fun w => g0 w a) z =
          (fderiv ℝ g0 z (esg c 1)) a := fun g0 z hg0 a c => by
      have hc : HasFDerivAt (fun w => g0 w a) ((epr a).comp (fderiv ℝ g0 z)) z :=
        (epr a).hasFDerivAt.comp z hg0.hasFDerivAt
      rw [cd_fd c hc]; rfl
    refine ⟨?_, ?_⟩ <;> ext a b
    · dsimp only [K]; simp only [Matrix.one_apply, hcd_eq F x hdF, hcd_eq G (F x) hdG]
      exact hmat (fderiv ℝ G (F x)) (fderiv ℝ F x) h1 a b
    · dsimp only [K]; simp only [Matrix.one_apply, hcd_eq F x hdF, hcd_eq G (F x) hdG]
      exact hmat (fderiv ℝ F x) (fderiv ℝ G (F x)) h2 a b
  have hpull : ∀ᶠ x in nhds x₀, ∀ i j : Fin 6, chartMetric (gFm m s) p x i j =
        ∑ r : Fin 6, ∑ q : Fin 6, cderiv i (fun z => F z r) x *
            chartMetric (gFm m t) (e p) (F x) r q *
            cderiv j (fun z => F z q) x := by
    filter_upwards [hU_mem, ev_c3 hF_sm] with x ⟨hxt, hxe⟩ hFx i j
    have hFxt : F x ∈ eq.target := eq.map_source hxe
    have hmd_ps : MDifferentiableAt I6 I6 ep.symm x := ((contMDiffOn_chart_symm (I := I6)
        (n := ↑(⊤ : ℕ∞)) (x := p)).contMDiffAt
        (ep.open_target.mem_nhds hxt)).mdifferentiableAt (by simp)
    have hmd_qs : MDifferentiableAt I6 I6 eq.symm (F x) := ((contMDiffOn_chart_symm (I := I6)
        (n := ↑(⊤ : ℕ∞)) (x := e p)).contMDiffAt
        (eq.open_target.mem_nhds hFxt)).mdifferentiableAt (by simp)
    have hmd_e : MDifferentiableAt I6 I6 e (ep.symm x) := he.contMDiffAt.mdifferentiableAt (by simp)
    have hev_comp : (fun z => eq.symm (F z)) =ᶠ[nhds x] (e ∘ ep.symm) := by
      have hopen : IsOpen (ep.target ∩ (fun z => e (ep.symm z)) ⁻¹' eq.source) :=
        (e.continuous.comp_continuousOn ep.symm.continuousOn).isOpen_inter_preimage
          ep.open_target eq.open_source
      filter_upwards [hopen.mem_nhds ⟨hxt, hxe⟩] with z ⟨_, hze⟩; exact eq.left_inv hze
    have hD_eq' : ∀ k : Fin 6, mfderiv I6 I6 e (ep.symm x) (mfderiv I6 I6 ep.symm x (esg k 1)) =
        ∑ r : Fin 6, cderiv k (fun z => F z r) x • mfderiv I6 I6
            eq.symm (F x) (esg r 1) := fun k => by
      have h1 := mfderiv_comp x hmd_e hmd_ps
      have h2 := mfderiv_comp x hmd_qs ((hFx.differentiableAt (by norm_num)).mdifferentiableAt)
      have happ : mfderiv I6 I6 e (ep.symm x) (mfderiv I6 I6 ep.symm x (esg k 1)) = mfderiv I6 I6
            eq.symm (F x) (mfderiv I6 I6 F x (esg k 1)) :=
        congrArg (fun M => M (esg k 1)) (h1.symm.trans (hev_comp.symm.mfderiv_eq.trans h2))
      rw [happ]
      have hfv : (show Model 6 from mfderiv I6 I6 F x (esg k 1)) =
          ∑ r : Fin 6, cderiv k (fun z => F z r) x •
            (esg r 1 : Model 6) := by
        have hm : mfderiv I6 I6 F x = fderiv ℝ F x := mfderiv_eq_fderiv
        refine (congrArg (fun M => (show Model 6 from M (esg k 1))) hm).trans
          ((piLp_eq_sum_single (fderiv ℝ F x (esg k 1))).trans ?_)
        refine sum_congr rfl fun r _ => ?_
        congr 1
        have hc : HasFDerivAt (fun z => F z r) ((epr r).comp (fderiv ℝ F x)) x :=
          (epr r).hasFDerivAt.comp x
            (hFx.differentiableAt (by norm_num)).hasFDerivAt
        rw [cd_fd k hc]; rfl
      let Dq : Model 6 →L[ℝ] TangentSpace I6 (eq.symm (F x)) := mfderiv I6 I6 eq.symm (F x)
      exact (congrArg Dq hfv).trans
        (by rw [map_sum]; exact sum_congr rfl fun r _ => map_smul Dq _ _)
    have hpt : eq.symm (F x) = e (ep.symm x) := eq.left_inv hxe
    have hbil : ∀ (q' : Mf m), q' = e (ep.symm x) → ∀ (u0 v0 : Model 6),
        (gFm m t).inner (e (ep.symm x)) u0 v0 = (gFm m t).inner q' u0 v0 := by
      rintro _ rfl _ _; rfl
    let ui : Model 6 := ∑ r : Fin 6, cderiv i (fun z => F z r) x • (mfderiv I6 I6
          eq.symm (F x) (esg r 1) : Model 6)
    let uj : Model 6 := ∑ q : Fin 6, cderiv j (fun z => F z q) x • (mfderiv I6 I6
          eq.symm (F x) (esg q 1) : Model 6)
    have hstep1 : chartMetric (gFm m s) p x i j =
        (gFm m t).inner (e (ep.symm x)) ui uj := by
      have hi' : (mfderiv I6 I6 e (ep.symm x) (mfderiv I6 I6
            ep.symm x (esg i 1)) : Model 6) = ui := hD_eq' i
      have hj' : (mfderiv I6 I6 e (ep.symm x) (mfderiv I6 I6
            ep.symm x (esg j 1)) : Model 6) = uj := hD_eq' j
      exact (hiso (ep.symm x) _ _).trans (by rw [hi', hj'])
    have hstep2 : (gFm m t).inner (eq.symm (F x)) ui uj =
        ∑ r : Fin 6, ∑ q : Fin 6, cderiv i (fun z => F z r) x *
          chartMetric (gFm m t) (e p) (F x) r q *
          cderiv j (fun z => F z q) x := by
      let gi : Model 6 →L[ℝ] Model 6 →L[ℝ] ℝ := (gFm m t).inner (eq.symm (F x))
      have hs1 : gi ui = ∑ r : Fin 6, cderiv i (fun z => F z r) x • gi (mfderiv I6 I6
            eq.symm (F x) (esg r 1)) := by
        exact (_root_.map_sum gi _ _).trans (sum_congr rfl fun r _ => gi.map_smul _ _)
      change (gi ui) uj = _; rw [hs1, _root_.sum_apply]; refine sum_congr rfl fun r _ => ?_
      rw [smul_apply, smul_eq_mul]; let gir := gi (mfderiv I6 I6 eq.symm (F x) (esg r 1))
      have hs2 : gir uj = ∑ q : Fin 6, cderiv j (fun z => F z q) x *
          chartMetric (gFm m t) (e p) (F x) r q := by
        exact (_root_.map_sum gir _ _).trans
          (sum_congr rfl fun q _ => (gir.map_smul _ _).trans (smul_eq_mul _ _))
      rw [hs2, mul_sum]; exact sum_congr rfl fun q _ => by ring
    exact hstep1.trans ((hbil (eq.symm (F x)) hpt ui uj).trans hstep2)
  have hht_ev : chartMetric (gFm m t) (e p) =ᶠ[nhds (F x₀)]
      mDg m (wFm m t) := by
    filter_upwards [eq.open_target.mem_nhds (hFx₀.symm ▸ hy₀)] with w hw; exact cm_gF m t (e p) hw
  have hbd_sm : ∀ (r : Fin 6) (w : Model 6),
      ContDiffAt ℝ ↑(⊤ : ℕ∞) (fun z => dBs m z r) w := fun r w => by
    have hc : ∀ l : Fin 6, ContDiffAt ℝ ↑(⊤ : ℕ∞) (fun z : Model 6 => z l) w :=
      fun l => (epr l).contDiff.contDiffAt
    have hsq : ContDiffAt ℝ ↑(⊤ : ℕ∞) (fun z : Model 6 => (1 + sq3 (uSp z)) ^ 2) w :=
      (contDiffAt_const.add ((((hc 3).pow 2).add ((hc 4).pow 2)).add ((hc 5).pow 2))).pow 2
    fin_cases r <;> unfold dBs
    · exact contDiffAt_const
    · exact contDiff_exp.contDiffAt.comp w (contDiffAt_const.mul (hc 0))
    · exact contDiff_exp.contDiffAt.comp w (contDiffAt_const.mul (hc 0))
    · exact contDiffAt_const.div hsq (pow_ne_zero 2 (q3_p _).ne')
    · exact contDiffAt_const.div hsq (pow_ne_zero 2 (q3_p _).ne')
    · exact contDiffAt_const.div hsq (pow_ne_zero 2 (q3_p _).ne')
  have hdiag_inv : ∀ w : Model 6, (mDg m (wFm m t) w)⁻¹ =
      Matrix.diagonal (fun r : Fin 6 => (wFm m t (w 0) * dBs m w r)⁻¹) := fun w =>
    Matrix.inv_eq_left_inv (by
      change _ * Matrix.diagonal _ = 1; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext r
      exact inv_mul_cancel₀ (mul_ne_zero (wFm_ps m t _).ne' (dBp m w r).ne'))
  have hmd_sm : ∀ r q : Fin 6, ContDiffAt ℝ ↑(⊤ : ℕ∞)
      (fun w => chartMetric (gFm m t) (e p) w r q) (F x₀) := fun r q => by
    have h1 : ContDiffAt ℝ ↑(⊤ : ℕ∞)
        (fun w => mDg m (wFm m t) w r q) (F x₀) := by
      by_cases hrq : r = q
      · subst hrq; simp only [mDg, Matrix.diagonal_apply_eq]
        exact ((wFm_sm m t).contDiffAt.comp (F x₀)
          (epr 0).contDiff.contDiffAt).mul (hbd_sm r (F x₀))
      · simp only [mDg, Matrix.diagonal_apply_ne _ hrq]; exact contDiffAt_const
    exact h1.congr_of_eventuallyEq (hht_ev.mono fun w hw => congrFun (congrFun hw r) q)
  have hmd_inv_sm : ∀ c d : Fin 6, ContDiffAt ℝ ↑(⊤ : ℕ∞)
      (fun w => ((chartMetric (gFm m t) (e p) w)⁻¹) c d) (F x₀) := fun c d => by
    have h1 : ContDiffAt ℝ ↑(⊤ : ℕ∞)
        (fun w => ((mDg m (wFm m t) w)⁻¹) c d) (F x₀) := by
      simp only [hdiag_inv]
      by_cases hcd : c = d
      · subst hcd; simp only [Matrix.diagonal_apply_eq]
        exact (((wFm_sm m t).contDiffAt.comp (F x₀)
          (epr 0).contDiff.contDiffAt).mul (hbd_sm c (F x₀))).inv
          (mul_ne_zero (wFm_ps m t _).ne' (dBp m _ c).ne')
      · simp only [Matrix.diagonal_apply_ne _ hcd]; exact contDiffAt_const
    exact h1.congr_of_eventuallyEq (hht_ev.mono fun w hw => by
      change (chartMetric (gFm m t) (e p) w)⁻¹ c d = (mDg m (wFm m t) w)⁻¹ c d
      rw [hw])
  have hht_F : ∀ᶠ x in nhds x₀, chartMetric (gFm m t) (e p) (F x) = mDg m (wFm m t) (F x) :=
    hF_sm.continuousAt.preimage_mem_nhds hht_ev
  have hht_symm : ∀ᶠ x in nhds x₀, ∀ r q, chartMetric (gFm m t) (e p) (F x) r q =
        chartMetric (gFm m t) (e p) (F x) q r :=
    hht_F.mono fun x hx r q => by
      rw [hx]; unfold mDg
      by_cases hrq : r = q
      · rw [hrq]
      · rw [Matrix.diagonal_apply_ne _ hrq, Matrix.diagonal_apply_ne _ (Ne.symm hrq)]
  have hht_inv : ∀ᶠ x in nhds x₀,
      (chartMetric (gFm m t) (e p) (F x))⁻¹ * chartMetric (gFm m t) (e p) (F x) = 1 :=
    hht_F.mono fun x hx => by
      rw [hx, hdiag_inv]; change _ * Matrix.diagonal _ = 1
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext r
      exact inv_mul_cancel₀ (mul_ne_zero (wFm_ps m t _).ne' (dBp m _ r).ne')
  have hric_entry : ∀ i j : Fin 6, rs i j = ∑ r : Fin 6, ∑ q : Fin 6, cderiv i (fun z => F z r) x₀ *
        cderiv j (fun z => F z q) x₀ * rt r q := fun i j => by
    have h := rc_pb hF_sm hK_sm hmd_sm hmd_inv_sm hht_symm hht_inv hKJ hpull i j
    simpa only [rs, rt, hFx₀] using h
  have hg_entry : ∀ i j : Fin 6, gs i j = ∑ r : Fin 6, ∑ q : Fin 6, cderiv i (fun z => F z r) x₀ *
        cderiv j (fun z => F z q) x₀ * gt r q := fun i j => by
    have h := hpull.self_of_nhds i j; simp only [gs, gt, hFx₀] at h ⊢; rw [h]
    exact sum_congr rfl fun r _ => sum_congr rfl fun q _ => by ring
  have hLu : ∀ (u : Model 6) (r : Fin 6),
      L u r = ∑ i : Fin 6, u i * cderiv i (fun z => F z r) x₀ := fun u r => by
    have h1 : L u = ∑ i : Fin 6, u i • L (esg i 1) := by
      conv_lhs => rw [piLp_eq_sum_single u]
      rw [map_sum]; exact sum_congr rfl fun i _ => map_smul _ _ _
    rw [h1, WithLp.ofLp_sum, Finset.sum_apply]; refine sum_congr rfl fun i _ => ?_
    have hpr : cderiv i (fun z => F z r) x₀ = L (esg i 1) r := by
      have hc : HasFDerivAt (fun z => F z r) ((epr r).comp L) x₀ := (epr r).hasFDerivAt.comp x₀
          (hF_sm.differentiableAt (by simp)).hasFDerivAt
      rw [cd_fd i hc]; rfl
    rw [PiLp.smul_apply, smul_eq_mul, hpr]
  have hbilin : ∀ (A B : Matrix (Fin 6) (Fin 6) ℝ),
      (∀ i j, A i j = ∑ r, ∑ q, cderiv i (fun z => F z r) x₀ *
        cderiv j (fun z => F z q) x₀ * B r q) →
      ∀ u v : Model 6, (∑ i, ∑ j, u i * A i j * v j) =
        ∑ r, ∑ q, (L u) r * B r q * (L v) q := by
    intro A B hAB u v; simp only [hAB, hLu, sum_mul, mul_sum]
    calc _ = ∑ i, ∑ r, ∑ q, ∑ j,
          u i * cderiv i (fun z => F z r) x₀ * B r q * (v j * cderiv j (fun z => F z q) x₀) :=
          sum_congr rfl fun i _ => by
            rw [sum_comm]; refine sum_congr rfl fun r _ => ?_
            rw [sum_comm]; exact sum_congr rfl fun q _ => sum_congr rfl fun j _ => by ring
      _ = ∑ r, ∑ i, ∑ q, ∑ j, u i * cderiv i (fun z => F z r) x₀ * B r q *
            (v j * cderiv j (fun z => F z q) x₀) := sum_comm
      _ = ∑ r, ∑ q, ∑ i, ∑ j, u i * cderiv i (fun z => F z r) x₀ * B r q *
            (v j * cderiv j (fun z => F z q) x₀) :=
          sum_congr rfl fun r _ => sum_comm
      _ = _ := sum_congr rfl fun r _ => sum_congr rfl fun q _ =>
          sum_comm
  have hL_bij : Function.Bijective L := by
    let Linv : Model 6 →L[ℝ] Model 6 := fderiv ℝ G (F x₀)
    have h1 : Linv.comp L = ContinuousLinearMap.id ℝ (Model 6) := by
      have hc : HasFDerivAt (G ∘ F) (Linv.comp L) x₀ :=
        ((hFx₀.symm ▸ hG_sm).differentiableAt (by simp)).hasFDerivAt.comp x₀
          (hF_sm.differentiableAt (by simp)).hasFDerivAt
      rw [← hc.fderiv, (show G ∘ F =ᶠ[nhds x₀] id from hGF).fderiv_eq, fderiv_id]
    have h2 : L.comp Linv = ContinuousLinearMap.id ℝ (Model 6) := by
      have hGF0 : G y₀ = x₀ := hGy₀
      have hc : HasFDerivAt (F ∘ G) ((fderiv ℝ F (G y₀)).comp (fderiv ℝ G y₀)) y₀ :=
        (hGF0.symm ▸ (hF_sm.differentiableAt (by simp)).hasFDerivAt).comp y₀
          (hG_sm.differentiableAt (by simp)).hasFDerivAt
      have heq := hc.fderiv.symm.trans
        ((show F ∘ G =ᶠ[nhds y₀] id from hFG).fderiv_eq.trans fderiv_id)
      simpa only [Linv, L, hGF0, hFx₀] using heq
    exact ⟨fun u v huv => by
        simpa only [← ContinuousLinearMap.comp_apply, h1, ContinuousLinearMap.id_apply] using
          congrArg Linv huv,
      fun w => ⟨Linv w, by
        simp only [← ContinuousLinearMap.comp_apply, h2, ContinuousLinearMap.id_apply]⟩⟩
  exact ⟨hL_bij, hbilin gs gt hg_entry, hbilin rs rt hric_entry⟩
private def mSl (m : ℕ) (s : Time) : Set (Mf m) :=
  { p | ∃ k : ℤ, chartAt (Model 6) p p 0 = -bet m * s.1 + (k : ℝ) }
private lemma m_mSl (m : ℕ) (s : Time) (p : Mf m) :
    p ∈ mSl m s ↔ ∃ r : ℝ × ℝ, p.1 = sMk m (-bet m * s.1, r.1, r.2) := by
  rcases chart_mem_atlas (Model 6) p with ⟨bp, sp, hbp⟩
  have hp_sol : sMk m (uSl (chartAt (Model 6) p p)) = p.1 := by
    have h := congrArg Prod.fst ((chartAt (Model 6) p).left_inv (mem_chart_source _ p))
    simpa only [hbp, mCs] using h
  constructor
  · rintro ⟨k, hk⟩; let y := solAct m (-k, 0, 0) (uSl (chartAt (Model 6) p p))
    have hy1 : y.1 = -bet m * s.1 := by
      change chartAt (Model 6) p p 0 + ((-k : ℤ) : ℝ) = _; push_cast; linarith
    refine ⟨(y.2.1, y.2.2), ?_⟩
    have hy_eq : (-bet m * s.1, y.2.1, y.2.2) = y := Prod.ext hy1.symm rfl; rw [hy_eq, ← hp_sol]
    exact Quotient.sound (s := sRl m) ⟨(-k, 0, 0), rfl⟩
  · rintro ⟨r, hr⟩
    rcases Quotient.exact (s := sRl m) (hr.symm.trans hp_sol.symm) with ⟨⟨k, _, _⟩, hact⟩
    exact ⟨k, (congrArg Prod.fst hact).symm⟩
private lemma iso_mSl (m : ℕ) (s t : Time) (e : Mf m ≃ₜ Mf m) (he : ContMDiff I6 I6 ↑(⊤ : ℕ∞) e)
    (hesym : ContMDiff I6 I6 ↑(⊤ : ℕ∞) e.symm)
    (hiso : ∀ p v w, (gFm m s).inner p v w = (gFm m t).inner (e p) (mfderiv I6 I6 e p v)
      (mfderiv I6 I6 e p w))
    (p : Mf m) (hp : p ∈ mSl m s) :
    e p ∈ mSl m t ∧
    ∀ i : Fin 6, (i = 1 ∨ i = 2) → ∀ l : Fin 6, l ≠ 1 → l ≠ 2 →
      fderiv ℝ (fun x => chartAt (Model 6) (e p) (e ((chartAt (Model 6) p).symm x)))
        (chartAt (Model 6) p p) (esg i 1) l = 0 := by
  rcases uSpc m with
    ⟨_, umin, E, _, humin0, humin1, _, _, hE_neg, hE_umin, _, _, hbounds, heq_min, hham, hode⟩
  rcases i_ric m s t e he hesym hiso p with ⟨hL_bij, hg_eq, hr_eq⟩; set ep := chartAt (Model 6) p
  set eq := chartAt (Model 6) (e p); set x₀ := ep p; set y₀ := eq (e p)
  set L := fderiv ℝ (fun x => eq (e (ep.symm x))) x₀; set θs := x₀ 0 + 1 / 2 + bet m * s.1
  set θt := y₀ 0 + 1 / 2 + bet m * t.1
  have hus_min : uDl m θs = umin := by
    rcases hp with ⟨k, hk⟩
    exact (heq_min θs).mpr ⟨k, by change x₀ 0 + 1 / 2 + bet m * s.1 = _; rw [hk]; ring⟩
  have hups_zero : deriv (uDl m) θs = 0 := by
    have hh := hham θs; rw [hus_min, hE_umin] at hh; nlinarith [sq_nonneg (deriv (uDl m) θs)]
  have hric_quad : ∀ (r : Time) (q : Mf m), let z := chartAt (Model 6) q q
      let θ := z 0 + 1 / 2 + bet m * r.1
      let u := uDl m θ; let up := deriv (uDl m) θ; let gr := chartMetric (gFm m r) q z
      let rr := ricci (chartMetric (gFm m r) q) z
      (∀ i : Fin 6, 0 < gr i i) ∧
      (∀ v : Model 6, (∑ i, ∑ j, v i * gr i j * v j) = ∑ i, v i ^ 2 * gr i i) ∧
      (∀ v w : Model 6, (∑ i, ∑ j, v i * rr i j * w j) = v 0 * w 0 * (ei0 m E u * gr 0 0) +
        v 1 * w 1 * ((eiT m E u + 2 * lam m * up / u ^ 2) * gr 1 1) +
        v 2 * w 2 * ((eiT m E u - 2 * lam m * up / u ^ 2) * gr 2 2) +
        (v 3 * w 3 * gr 3 3 + v 4 * w 4 * gr 4 4 + v 5 * w 5 * gr 5 5) * eiS m E u) := by
    intro r q z θ u up gr rr
    have hz : z ∈ (chartAt (Model 6) q).target :=
      (chartAt (Model 6) q).map_source (mem_chart_source _ q)
    have hgr : gr = Matrix.diagonal (fun i => u * dBs m z i) := cm_gF m r q hz
    rcases rc_eg m r q hham hode with ⟨hoff, h0, h1, h2, hsph⟩
    refine ⟨fun i => by
        rw [hgr, Matrix.diagonal_apply_eq]
        exact mul_pos (uPos m θ) (dBp m z i),
      fun v => ?_, fun v w => ?_⟩
    · refine sum_congr rfl fun i _ => ?_
      rw [sum_eq_single i (fun j _ hji => by
        rw [hgr, Matrix.diagonal_apply_ne _ hji.symm]; ring)
        (fun hi => absurd (mem_univ i) hi)]
      ring
    · have hdiag : (∑ i, ∑ j, v i * rr i j * w j) = ∑ i, v i * rr i i * w i :=
        sum_congr rfl fun i _ => sum_eq_single i
          (fun j _ hji => by
            have hz0 : rr i j = 0 := hoff i j hji.symm
            rw [hz0]; ring)
          (fun hi => absurd (mem_univ i) hi)
      have hr0 : rr 0 0 = ei0 m E u * gr 0 0 := h0
      have hr1 : rr 1 1 = (eiT m E u + 2 * lam m * up / u ^ 2) * gr 1 1 := h1
      have hr2 : rr 2 2 = (eiT m E u - 2 * lam m * up / u ^ 2) * gr 2 2 := h2
      have hr3 : rr 3 3 = eiS m E u * gr 3 3 := hsph 3 (by norm_num)
      have hr4 : rr 4 4 = eiS m E u * gr 4 4 := hsph 4 (by norm_num)
      have hr5 : rr 5 5 = eiS m E u * gr 5 5 := hsph 5 (by norm_num)
      rw [hdiag, Fin.sum_univ_six, hr0, hr1, hr2, hr3, hr4, hr5]; ring
  rcases hric_quad s p with ⟨hgs_pos, hgs_q, hrs_q⟩
  rcases hric_quad t (e p) with ⟨hgt_pos, hgt_q, hrt_q⟩
  rcases eg_or m humin0 humin1 hE_neg hE_umin (hbounds θt).1 (hham θt) with
    ⟨ht0, ht1, ht2, ht_le, ht_iff, h0_lt_t2, ht2_lt_s3⟩
  have hut_min : uDl m θt = umin := by
    let v₃ : Model 6 := esg 3 1; have hv3_r := hr_eq v₃ v₃; have hv3_g := hg_eq v₃ v₃
    rw [hrs_q, hrt_q] at hv3_r; rw [hgs_q, hgt_q] at hv3_g; dsimp only [v₃] at hv3_r
    simp only [es6, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, one_mul, zero_add,
      add_zero] at hv3_r
    rw [hus_min] at hv3_r
    simp only [v₃, es6, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, one_pow, zero_mul, one_mul,
      Fin.sum_univ_six, zero_add, add_zero] at hv3_g
    set gt0 := chartMetric (gFm m t) (e p) y₀; set gs3 := chartMetric (gFm m s) p x₀ 3 3
    set ut := uDl m θt; set upt := deriv (uDl m) θt
    have hle_t : (L v₃) 0 * (L v₃) 0 * (ei0 m E ut * gt0 0 0) +
        (L v₃) 1 * (L v₃) 1 * ((eiT m E ut + 2 * lam m * upt / ut ^ 2) * gt0 1 1) +
        (L v₃) 2 * (L v₃) 2 * ((eiT m E ut - 2 * lam m * upt / ut ^ 2) * gt0 2 2) +
        ((L v₃) 3 * (L v₃) 3 * gt0 3 3 + (L v₃) 4 * (L v₃) 4 * gt0 4 4 +
          (L v₃) 5 * (L v₃) 5 * gt0 5 5) * eiS m E ut ≤
        gs3 * eiS m E ut := by
      have h0le : (L v₃) 0 * (L v₃) 0 * (ei0 m E ut * gt0 0 0) ≤
          (L v₃) 0 ^ 2 * gt0 0 0 * eiS m E ut := by
        rw [show (L v₃) 0 * (L v₃) 0 * (ei0 m E ut * gt0 0 0) =
          (L v₃) 0 ^ 2 * gt0 0 0 * ei0 m E ut by ring]
        exact mul_le_mul_of_nonneg_left ht0.le (mul_nonneg (sq_nonneg _) (hgt_pos 0).le)
      have h1le : (L v₃) 1 * (L v₃) 1 * ((eiT m E ut + 2 * lam m * upt / ut ^ 2) * gt0 1 1) ≤
          (L v₃) 1 ^ 2 * gt0 1 1 * eiS m E ut := by
        rw [show (L v₃) 1 * (L v₃) 1 * ((eiT m E ut + 2 * lam m * upt / ut ^ 2) * gt0 1 1) =
          (L v₃) 1 ^ 2 * gt0 1 1 * (eiT m E ut + 2 * lam m * upt / ut ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left ht1.le (mul_nonneg (sq_nonneg _) (hgt_pos 1).le)
      have h2le : (L v₃) 2 * (L v₃) 2 * ((eiT m E ut - 2 * lam m * upt / ut ^ 2) * gt0 2 2) ≤
          (L v₃) 2 ^ 2 * gt0 2 2 * eiS m E ut := by
        rw [show (L v₃) 2 * (L v₃) 2 * ((eiT m E ut - 2 * lam m * upt / ut ^ 2) * gt0 2 2) =
          (L v₃) 2 ^ 2 * gt0 2 2 * (eiT m E ut - 2 * lam m * upt / ut ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left ht2.le (mul_nonneg (sq_nonneg _) (hgt_pos 2).le)
      have heq_s : gs3 * eiS m E ut =
          ((L v₃) 0 ^ 2 * gt0 0 0 + (L v₃) 1 ^ 2 * gt0 1 1 + (L v₃) 2 ^ 2 * gt0 2 2 +
            ((L v₃) 3 * (L v₃) 3 * gt0 3 3 + (L v₃) 4 * (L v₃) 4 * gt0 4 4 +
              (L v₃) 5 * (L v₃) 5 * gt0 5 5)) * eiS m E ut := by
        congr 1; rw [hv3_g]; ring
      rw [heq_s, add_mul, add_mul, add_mul]; linarith
    have hge_s3 : eiS m E umin ≤ eiS m E ut :=
      le_of_mul_le_mul_left (hv3_r.trans_le hle_t) (hgs_pos 3)
    exact ht_iff.mp (le_antisymm ht_le hge_s3)
  have hupt_zero : deriv (uDl m) θt = 0 := by
    have hh := hham θt; rw [hut_min, hE_umin] at hh; nlinarith [sq_nonneg (deriv (uDl m) θt)]
  have hep_min : e p ∈ mSl m t := by
    rcases (heq_min θt).mp hut_min with ⟨k, hk⟩
    exact ⟨k, by linarith [show θt = y₀ 0 + 1 / 2 + bet m * t.1 from rfl]⟩
  refine ⟨hep_min, fun i hi l hl1 hl2 => ?_⟩
  let ei : Model 6 := esg i 1; let el : Model 6 := esg l 1; rcases hL_bij.2 el with ⟨w, hw⟩
  have hriw := hr_eq ei w
  have hgiw : (∑ a, ∑ b, ei a * chartMetric (gFm m s) p x₀ a b * w b) =
      ∑ a, ∑ b, (L ei) a * chartMetric (gFm m t) (e p) y₀ a b * el b := by
    rw [← hw]; exact hg_eq ei w
  rw [hw, hrs_q, hrt_q, hus_min, hut_min, hups_zero, hupt_zero] at hriw
  have hgiw_s : (∑ a, ∑ b, ei a * chartMetric (gFm m s) p x₀ a b * w b) =
      w i * chartMetric (gFm m s) p x₀ i i := by
    have hs0 := cm_gF m s p (ep.map_source (mem_chart_source _ p))
    rw [sum_eq_single i (fun a _ hai => by simp [ei, hai]) (fun h => absurd (mem_univ i) h),
      sum_eq_single i (fun b _ hbi => by rw [hs0, Matrix.diagonal_apply_ne _ hbi.symm]; ring)
      (fun h => absurd (mem_univ i) h)]
    simp [ei]; ring
  have hgiw_t : (∑ a, ∑ b, (L ei) a * chartMetric (gFm m t) (e p) y₀ a b * el b) =
      (L ei) l * chartMetric (gFm m t) (e p) y₀ l l := by
    have ht0' := cm_gF m t (e p) (eq.map_source (mem_chart_source _ (e p)))
    rw [sum_eq_single l (fun a _ hal => by
        refine sum_eq_zero fun b _ => ?_
        by_cases hbl : b = l
        · subst hbl; rw [ht0', Matrix.diagonal_apply_ne _ hal]; ring
        · simp [el, hbl])
      (fun h => absurd (mem_univ l) h),
      sum_eq_single l (fun b _ hbl => by simp [el, hbl])
      (fun h => absurd (mem_univ l) h)]
    simp [el]
  have hlhs : (ei 0 * w 0 * (ei0 m E umin * chartMetric (gFm m s) p x₀ 0 0) +
      ei 1 * w 1 * ((eiT m E umin + 2 * lam m * 0 / umin ^ 2) * chartMetric (gFm m s) p x₀ 1 1) +
      ei 2 * w 2 * ((eiT m E umin - 2 * lam m * 0 / umin ^ 2) * chartMetric (gFm m s) p x₀ 2 2) +
      (ei 3 * w 3 * chartMetric (gFm m s) p x₀ 3 3 + ei 4 * w 4 * chartMetric (gFm m s) p x₀ 4 4 +
        ei 5 * w 5 * chartMetric (gFm m s) p x₀ 5 5) * eiS m E umin) =
      eiT m E umin * ((L ei) l * chartMetric (gFm m t) (e p) y₀ l l) := by
    rw [← hgiw_t, ← hgiw, hgiw_s]
    rcases hi with rfl | rfl <;>
      simp only [ei, es6, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_div, add_zero,
        sub_zero, zero_mul, one_mul, zero_add] <;> ring1
  rw [hlhs] at hriw; have hgll : 0 < chartMetric (gFm m t) (e p) y₀ l l := hgt_pos l
  have hkill : ∀ {μ : ℝ}, μ ≠ eiT m E umin →
      eiT m E umin * ((L ei) l * chartMetric (gFm m t) (e p) y₀ l l) =
        (L ei) l * (μ * chartMetric (gFm m t) (e p) y₀ l l) → (L ei) l = 0 :=
    fun {μ} hne heq => by
      have h0 : (eiT m E umin - μ) * chartMetric (gFm m t) (e p) y₀ l l * (L ei) l = 0 :=
        by linarith
      exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (sub_ne_zero.mpr hne.symm) hgll.ne')
  have hrhs_l : ∀ {μ : ℝ}, l = 0 ∧ μ = ei0 m E umin ∨ (l = 3 ∨ l = 4 ∨ l = 5) ∧
      μ = eiS m E umin →
      (L ei) 0 * el 0 * (ei0 m E umin * chartMetric (gFm m t) (e p) y₀ 0 0) +
      (L ei) 1 * el 1 * ((eiT m E umin + 2 * lam m * 0 / umin ^ 2) *
        chartMetric (gFm m t) (e p) y₀ 1 1) +
      (L ei) 2 * el 2 * ((eiT m E umin - 2 * lam m * 0 / umin ^ 2) *
        chartMetric (gFm m t) (e p) y₀ 2 2) +
      ((L ei) 3 * el 3 * chartMetric (gFm m t) (e p) y₀ 3 3 +
        (L ei) 4 * el 4 * chartMetric (gFm m t) (e p) y₀ 4 4 +
        (L ei) 5 * el 5 * chartMetric (gFm m t) (e p) y₀ 5 5) * eiS m E umin =
      (L ei) l * (μ * chartMetric (gFm m t) (e p) y₀ l l) := by
    rintro μ (⟨rfl, rfl⟩ | ⟨rfl | rfl | rfl, rfl⟩) <;>
      (dsimp only [el]; simp only [es6, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring)
  fin_cases l
  · exact hkill h0_lt_t2.ne (hriw.trans (hrhs_l (Or.inl ⟨rfl, rfl⟩)))
  · exact absurd rfl hl1
  · exact absurd rfl hl2
  · exact hkill ht2_lt_s3.ne' (hriw.trans (hrhs_l (Or.inr ⟨Or.inl rfl, rfl⟩)))
  · exact hkill ht2_lt_s3.ne' (hriw.trans (hrhs_l (Or.inr ⟨Or.inr (Or.inl rfl), rfl⟩)))
  · exact hkill ht2_lt_s3.ne' (hriw.trans (hrhs_l (Or.inr ⟨Or.inr (Or.inr rfl), rfl⟩)))
private lemma fd2_zero {Ψ : ℝ × ℝ → ℝ × ℝ} {u₀ : ℝ × ℝ}
    (hΨ : ContDiffAt ℝ 3 Ψ u₀)
    (hiso : ∀ᶠ u in nhds u₀, ∀ v : ℝ × ℝ,
      (fderiv ℝ Ψ u v).1 ^ 2 + (fderiv ℝ Ψ u v).2 ^ 2 = v.1 ^ 2 + v.2 ^ 2) :
    fderiv ℝ (fderiv ℝ Ψ) u₀ = 0 := by
  let ip : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a b => a.1 * b.1 + a.2 * b.2
  have hpol : ∀ᶠ u in nhds u₀, ∀ v w : ℝ × ℝ,
      ip (fderiv ℝ Ψ u v) (fderiv ℝ Ψ u w) = ip v w := by
    filter_upwards [hiso] with u hu v w; have h1 := hu (v + w); have h2 := hu v; have h3 := hu w
    simp only [map_add, Prod.fst_add, Prod.snd_add] at h1; dsimp only [ip]; linarith
  let B := fderiv ℝ (fderiv ℝ Ψ) u₀; let L := fderiv ℝ Ψ u₀
  have hB_sym : ∀ z v : ℝ × ℝ, B z v = B v z := fun z v => by
    have h1 : ContDiffAt ℝ 2 (fun u => (Ψ u).1) u₀ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contDiffAt.comp u₀ (hΨ.of_le (by norm_num))
    have h2 : ContDiffAt ℝ 2 (fun u => (Ψ u).2) u₀ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffAt.comp u₀ (hΨ.of_le (by norm_num))
    have hproj : ∀ (prL : (ℝ × ℝ) →L[ℝ] ℝ) (a b : ℝ × ℝ),
        fderiv ℝ (fderiv ℝ (fun u => prL (Ψ u))) u₀ a b = prL (B a b) := fun prL a b => by
      have hfeq : fderiv ℝ (fun u => prL (Ψ u)) =ᶠ[nhds u₀] fun u => prL.comp (fderiv ℝ Ψ u) :=
        (hΨ.eventually (by simp)).mono fun u hu =>
          (prL.hasFDerivAt.comp u (hu.differentiableAt (by norm_num)).hasFDerivAt).fderiv
      let post : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
        ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ) ℝ prL
      have hbd : DifferentiableAt ℝ (fderiv ℝ Ψ) u₀ :=
        (hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have hc : HasFDerivAt (fun u => prL.comp (fderiv ℝ Ψ u)) (post.comp B) u₀ :=
        post.hasFDerivAt.comp u₀ hbd.hasFDerivAt
      rw [(hc.congr_of_eventuallyEq hfeq).fderiv]; rfl
    exact Prod.ext ((hproj (ContinuousLinearMap.fst ℝ ℝ ℝ) z v).symm.trans
        ((fd2_s h1 z v).trans (hproj (ContinuousLinearMap.fst ℝ ℝ ℝ) v z)))
      ((hproj (ContinuousLinearMap.snd ℝ ℝ ℝ) z v).symm.trans
        ((fd2_s h2 z v).trans (hproj (ContinuousLinearMap.snd ℝ ℝ ℝ) v z)))
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ Ψ) u₀ :=
    (hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hderiv_ip : ∀ z v w : ℝ × ℝ, ip (B z v) (L w) + ip (L v) (B z w) = 0 := by
    intro z v w
    let ev_v : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.apply ℝ (ℝ × ℝ) v
    let ev_w : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.apply ℝ (ℝ × ℝ) w
    have hdv : HasFDerivAt (fun u => fderiv ℝ Ψ u v) (ev_v.comp B) u₀ :=
      ev_v.hasFDerivAt.comp u₀ hfd_diff.hasFDerivAt
    have hdw : HasFDerivAt (fun u => fderiv ℝ Ψ u w) (ev_w.comp B) u₀ :=
      ev_w.hasFDerivAt.comp u₀ hfd_diff.hasFDerivAt
    let p1 : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
    let p2 : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
    have hd1 := (p1.hasFDerivAt.comp u₀ hdv).mul (p1.hasFDerivAt.comp u₀ hdw)
    have hd2 := (p2.hasFDerivAt.comp u₀ hdv).mul (p2.hasFDerivAt.comp u₀ hdw)
    have hd_all := hd1.add hd2
    have hconst : HasFDerivAt (fun u => ip (fderiv ℝ Ψ u v) (fderiv ℝ Ψ u w))
        (0 : (ℝ × ℝ) →L[ℝ] ℝ) u₀ :=
      (hasFDerivAt_const (ip v w) u₀).congr_of_eventuallyEq (hpol.mono fun u hu => hu v w)
    have happ : (L v).1 * (B z w).1 + (L w).1 * (B z v).1 +
        ((L v).2 * (B z w).2 + (L w).2 * (B z v).2) = 0 :=
      congrArg (fun M => M z) (hd_all.unique hconst)
    dsimp only [ip]; linarith
  have hL_inj : Function.Injective L.toLinearMap := fun v w hvw => by
    have h0 := hiso.self_of_nhds (v - w)
    have hsub : fderiv ℝ Ψ u₀ (v - w) = 0 := by
      change L (v - w) = 0; rw [map_sub, sub_eq_zero]; exact hvw
    rw [hsub] at h0; simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_sub, Prod.snd_sub] at h0; ext
    · nlinarith [sq_nonneg (v.1 - w.1), sq_nonneg (v.2 - w.2)]
    · nlinarith [sq_nonneg (v.1 - w.1), sq_nonneg (v.2 - w.2)]
  have hL_surj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hL_inj
  refine ContinuousLinearMap.ext fun z => ContinuousLinearMap.ext fun v => ?_
  rcases hL_surj (B z v) with ⟨w, hw⟩; have e1 := hderiv_ip z v w; have e2 := hderiv_ip v z w
  have e3 := hderiv_ip w z v; rw [hB_sym v z] at e2; rw [hB_sym w z, hB_sym w v] at e3
  have hip0 : ip (B z v) (L w) = 0 := by dsimp only [ip] at e1 e2 e3 ⊢; linarith
  have hip0' : (B z v).1 * (B z v).1 + (B z v).2 * (B z v).2 = 0 := by rw [hw] at hip0; exact hip0
  refine Prod.ext ?_ ?_
  · change (B z v).1 = 0; nlinarith [mul_self_nonneg (B z v).1, mul_self_nonneg (B z v).2]
  · change (B z v).2 = 0; nlinarith [mul_self_nonneg (B z v).1, mul_self_nonneg (B z v).2]
private lemma lQ_le {m : ℕ} (hm : 1 ≤ m) (s t : Time)
    (hiso_st : isometricMetrics (gFm m s) (gFm m t)) :
    lQd m (alp m * t.1) 0 1 ≤ lQd m (alp m * s.1) 0 1 := by
  rcases hiso_st with ⟨e, he, hesym, hiso⟩
  have hbl : bet m * lam m = alp m := div_mul_cancel₀ (alp m) (lm_p hm).ne'
  let z₀ : S3 := (sSt true).symm 0
  let ι : ℝ × ℝ → Mf m := fun r => (sMk m (-bet m * s.1, r.1, r.2), z₀)
  have hι_mem : ∀ r, ι r ∈ mSl m s := fun r =>
    (m_mSl m s (ι r)).mpr ⟨r, rfl⟩
  have hlift : ∀ r₀ : ℝ × ℝ, ∃ (ψ : ℝ × ℝ → ℝ × ℝ), ContDiffAt ℝ ↑(⊤ : ℕ∞) ψ r₀ ∧
      (∀ᶠ r in nhds r₀, (e (ι r)).1 = sMk m (-bet m * t.1, (ψ r).1, (ψ r).2)) ∧
      (∀ᶠ r in nhds r₀, ∀ v : ℝ × ℝ, exp (2 * (alp m * t.1)) * (fderiv ℝ ψ r v).1 ^ 2 +
          exp (-2 * (alp m * t.1)) * (fderiv ℝ ψ r v).2 ^ 2 =
        exp (2 * (alp m * s.1)) * v.1 ^ 2 +
          exp (-2 * (alp m * s.1)) * v.2 ^ 2) := by
    intro r₀; let bs : ℝ × ℝ × ℝ := (-bet m * s.1, r₀.1, r₀.2); let es := mCh m bs true
    have hι_Chart : ∀ r : ℝ × ℝ, ι r = es.symm (pk6 (-bet m * s.1, r.1, r.2) 0) :=
      fun r => by
        rw [mCs]
        have hu1 : uSl (pk6 (-bet m * s.1, r.1, r.2) 0) =
            (-bet m * s.1, r.1, r.2) := by simp [pk6, uSl]
        have hu2 : uSp (pk6 (-bet m * s.1, r.1, r.2) 0) = 0 := by
          ext i; fin_cases i <;> simp [pk6, uSp]
        rw [hu1, hu2]
    let packR : ℝ × ℝ → Model 6 := fun r => pk6 (-bet m * s.1, r.1, r.2) 0
    have hpack_sm : ContDiff ℝ ↑(⊤ : ℕ∞) packR := by
      have hpi : ContDiff ℝ ↑(⊤ : ℕ∞)
          (fun r => (EuclideanSpace.equiv (Fin 6) ℝ) (packR r)) := by
        rw [contDiff_pi]; intro i; fin_cases i
        · exact contDiff_const
        · exact contDiff_fst
        · exact contDiff_snd
        · exact contDiff_const
        · exact contDiff_const
        · exact contDiff_const
      exact (EuclideanSpace.equiv (Fin 6) ℝ).symm.contDiff.comp hpi
    have hpack_tgt : ∀ r, dist r r₀ < 1 / 4 → packR r ∈ es.target := fun r hr => by
      rw [mCt]; rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hr
      refine ⟨by simp [packR, pk6, uSl, bs], ?_⟩
      change (r.1 - r₀.1) ^ 2 + (r.2 - r₀.2) ^ 2 < (1 / 2) ^ 2
      have h1 : |r.1 - r₀.1| < 1 / 4 := hr.1; have h2 : |r.2 - r₀.2| < 1 / 4 := hr.2
      nlinarith [sq_abs (r.1 - r₀.1), sq_abs (r.2 - r₀.2), abs_nonneg (r.1 - r₀.1),
        abs_nonneg (r.2 - r₀.2)]
    have hι_sm : ∀ r, dist r r₀ < 1 / 4 → ContMDiffAt I2 I6
          ↑(⊤ : ℕ∞) ι r := fun r hr => by
      have h1 := contMDiffAt_symm_of_mem_maximalAtlas (I := I6) (n := ↑(⊤ : ℕ∞))
        (StructureGroupoid.subset_maximalAtlas _ (show es ∈ atlas (Model 6) (Mf m) from
          ⟨bs, true, rfl⟩)) (hpack_tgt r hr)
      exact (h1.comp r hpack_sm.contMDiff.contMDiffAt).congr_of_eventuallyEq
        (Eventually.of_forall hι_Chart)
    let eq₀ := chartAt (Model 6) (e (ι r₀))
    rcases chart_mem_atlas (Model 6) (e (ι r₀)) with ⟨bq₀, sq₀, hbq₀⟩
    have hep₀ : e (ι r₀) ∈ mSl m t := (iso_mSl m s t e he hesym hiso (ι r₀) (hι_mem r₀)).1
    rcases hep₀ with ⟨k₀, hk₀⟩
    let ψ : ℝ × ℝ → ℝ × ℝ := fun r =>
      let y := eq₀ (e (ι r))
      (exp ((-k₀ : ℤ) * lam m) * y 1, exp (-((-k₀ : ℤ) * lam m)) * y 2)
    have hsrc_ev : ∀ᶠ r in nhds r₀, dist r r₀ < 1 / 4 ∧ e (ι r) ∈ eq₀.source := by
      have hι_cont : ContinuousAt ι r₀ := (hι_sm r₀ (by simp)).continuousAt
      exact Filter.inter_mem (ball_mem_nhds r₀ (by norm_num))
        ((e.continuous.continuousAt.comp hι_cont).preimage_mem_nhds
          (eq₀.open_source.mem_nhds (mem_chart_source _ (e (ι r₀)))))
    have hcoords_sm : ContDiffAt ℝ ↑(⊤ : ℕ∞) (fun r => eq₀ (e (ι r))) r₀ :=
      contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_chart (I := I6)
          (n := ↑(⊤ : ℕ∞)) (x := e (ι r₀))).contMDiffAt
          (eq₀.open_source.mem_nhds (mem_chart_source _ (e (ι r₀))))).comp r₀
          (he.contMDiffAt.comp r₀ (hι_sm r₀ (by simp))))
    have hψ_sm : ContDiffAt ℝ ↑(⊤ : ℕ∞) ψ r₀ :=
      (contDiffAt_const.mul ((epr 1).contDiff.contDiffAt.comp r₀ hcoords_sm)).prodMk
        (contDiffAt_const.mul ((epr 2).contDiff.contDiffAt.comp r₀ hcoords_sm))
    have hθ_const : ∀ᶠ r in nhds r₀, eq₀ (e (ι r)) 0 = -bet m * t.1 + (k₀ : ℝ) := by
      let δ₀ : ℝ := (1 / 4 : ℝ)
      have hball_ev : ∀ᶠ r in nhds r₀, |eq₀ (e (ι r)) 0 - eq₀ (e (ι r₀)) 0| < (1 / 2 : ℝ) := by
        have hc0 : ContinuousAt (fun r => eq₀ (e (ι r)) 0) r₀ :=
          (EuclideanSpace.proj (0 : Fin 6)).continuous.continuousAt.comp hcoords_sm.continuousAt
        exact Metric.tendsto_nhds.mp hc0 (1 / 2) (by norm_num)
      filter_upwards [hsrc_ev, hball_ev] with r ⟨_, hre⟩ hclose
      have her_min : e (ι r) ∈ mSl m t := (iso_mSl m s t e he hesym hiso (ι r) (hι_mem r)).1
      rcases (m_mSl m t (e (ι r))).mp her_min with ⟨ur, hur⟩
      have hsol : sMk m (uSl (eq₀ (e (ι r)))) = (e (ι r)).1 := by
        have h := congrArg Prod.fst (eq₀.left_inv hre); simpa only [eq₀, hbq₀, mCs] using h
      rcases Quotient.exact (s := sRl m) (hur.symm.trans hsol.symm) with ⟨⟨kr, _, _⟩, hact⟩
      have hkr : eq₀ (e (ι r)) 0 = -bet m * t.1 + (kr : ℝ) := (congrArg Prod.fst hact).symm
      have hk_eq : kr = k₀ := by
        rw [hkr, hk₀] at hclose
        have h1 : |(kr : ℝ) - (k₀ : ℝ)| < 1 / 2 := by convert hclose using 2; ring
        rcases abs_lt.mp h1 with ⟨hl, hh⟩
        have z1 : (-1 : ℤ) < kr - k₀ :=
          by exact_mod_cast (show (-1 : ℝ) < (kr : ℝ) - k₀ by linarith)
        have z2 : kr - k₀ < 1 := by exact_mod_cast (show (kr : ℝ) - k₀ < 1 by linarith)
        omega
      rw [hkr, hk_eq]
    have hψ_sol : ∀ᶠ r in nhds r₀, (e (ι r)).1 = sMk m (-bet m * t.1, (ψ r).1, (ψ r).2) := by
      filter_upwards [hsrc_ev, hθ_const] with r ⟨_, hre⟩ hθr
      have hsol : (e (ι r)).1 = sMk m (uSl (eq₀ (e (ι r)))) := by
        have h := congrArg Prod.fst (eq₀.left_inv hre); simpa only [eq₀, hbq₀, mCs] using h.symm
      rw [hsol]; refine Quotient.sound (s := sRl m) ⟨(-k₀, 0, 0), ?_⟩
      have hl0 : lVc m 0 0 = (0, 0) := by unfold lVc lLn; simp
      simp only [solAct, uSl, hθr, hl0, add_zero, ψ]; refine Prod.ext (by push_cast; ring) rfl
    have hψ_iso : ∀ᶠ r in nhds r₀, ∀ v : ℝ × ℝ, exp (2 * (alp m * t.1)) * (fderiv ℝ ψ r v).1 ^ 2 +
          exp (-2 * (alp m * t.1)) * (fderiv ℝ ψ r v).2 ^ 2 =
        exp (2 * (alp m * s.1)) * v.1 ^ 2 +
          exp (-2 * (alp m * s.1)) * v.2 ^ 2 := by
      filter_upwards [hsrc_ev, hθ_const, ev_c3 hcoords_sm] with
        r ⟨hrd, hre⟩ hθr hcr v
      let vp : Model 6 := v.1 • (esg 1 1 : Model 6) + v.2 • (esg 2 1 : Model 6)
      have hpack_fd : HasFDerivAt packR ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (esg 1 1) +
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (esg 2 1)) r := by
        let euc := EuclideanSpace.equiv (Fin 6) ℝ
        let Lc : Fin 6 → ((ℝ × ℝ) →L[ℝ] ℝ) := fun i =>
          if i = 1 then ContinuousLinearMap.fst ℝ ℝ ℝ
          else if i = 2 then ContinuousLinearMap.snd ℝ ℝ ℝ else 0
        have hpi : HasFDerivAt (fun u => euc (packR u)) (ContinuousLinearMap.pi Lc) r := by
          rw [hasFDerivAt_pi]; intro i; fin_cases i
          · simpa [packR, pk6, euc, Lc] using hasFDerivAt_const (-bet m * s.1) r
          · simpa [packR, pk6, euc, Lc] using
              (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := r)
          · simpa [packR, pk6, euc, Lc] using
              (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := r)
          · simpa [packR, pk6, euc, Lc] using hasFDerivAt_const (0 : ℝ) r
          · simpa [packR, pk6, euc, Lc] using hasFDerivAt_const (0 : ℝ) r
          · simpa [packR, pk6, euc, Lc] using hasFDerivAt_const (0 : ℝ) r
        refine (euc.symm.toContinuousLinearMap.hasFDerivAt.comp r hpi).congr_fderiv ?_
        refine ContinuousLinearMap.ext fun u => PiLp.ext fun i => ?_
        fin_cases i <;> simp [Lc, euc]
      let vr := mfderiv I2 I6 ι r v
      have hvr_eq : vr = mfderiv I6
          I6 es.symm (packR r) vp := by
        have hmd_s := (contMDiffAt_symm_of_mem_maximalAtlas (I := I6) (n := ↑(⊤ : ℕ∞))
          (StructureGroupoid.subset_maximalAtlas _ (show es ∈ atlas (Model 6) (Mf m) from
            ⟨bs, true, rfl⟩)) (hpack_tgt r hrd)).mdifferentiableAt (by simp)
        have hcomp : mfderiv I2 I6 (es.symm ∘ packR) r v = mfderiv I6 I6
              es.symm (packR r) (mfderiv I2 I6 packR r v) :=
          congrArg (fun M => M v) (mfderiv_comp r hmd_s hpack_fd.differentiableAt.mdifferentiableAt)
        have hfun : ι = es.symm ∘ packR := funext hι_Chart
        have hpv : (show Model 6 from mfderiv I2
            I6 packR r v) = vp := by
          have hm : mfderiv I2 I6 packR r = fderiv ℝ packR r := mfderiv_eq_fderiv
          rw [hm, hpack_fd.fderiv]; rfl
        let Ds : Model 6 →L[ℝ] TangentSpace I6 (es.symm (packR r)) := mfderiv I6
          I6 es.symm (packR r)
        change mfderiv I2 I6 ι r v = _; rw [hfun]; exact hcomp.trans (congrArg Ds hpv)
      rcases uSpc m with
        ⟨_, umin, _, _, humin0, _, _, _, _, _, _, _, _, heq_min, _, _⟩
      have hu_min : ∀ (τ : Time) (k : ℤ), wFm m τ (-bet m * τ.1 + (k : ℝ)) = umin := fun τ k =>
        (heq_min _).mpr ⟨k, by ring⟩
      have hlhs_norm : (gFm m s).inner (ι r) vr vr = umin * (exp (2 * (alp m * s.1)) * v.1 ^ 2 +
            exp (-2 * (alp m * s.1)) * v.2 ^ 2) := by
        let pr := ι r; let cpr := chartAt (Model 6) pr
        have hmem : packR r ∈ (es.symm.trans cpr).source :=
          ⟨hpack_tgt r hrd, by
            change es.symm (packR r) ∈ cpr.source
            rw [← hι_Chart r]; exact mem_chart_source (Model 6) pr⟩
        rcases chart_mem_atlas (Model 6) pr with ⟨bpr, spr, hbpr⟩
        have hmem' : packR r ∈ ((mCh m bs true).symm.trans
            (mCh m bpr spr)).source := by simpa only [es, cpr, hbpr] using hmem
        rcases ex_tM m bs bpr true spr hmem' with ⟨g0, hsph, hev⟩
        have hmd_s := (contMDiffAt_symm_of_mem_maximalAtlas (I := I6) (n := ↑(⊤ : ℕ∞))
          (StructureGroupoid.subset_maximalAtlas _ (show es ∈ atlas (Model 6) (Mf m) from
            ⟨bs, true, rfl⟩)) (hpack_tgt r hrd)).mdifferentiableAt (by simp)
        have hvr_model : (vr : Model 6) = fderiv ℝ (trM m g0 (true != spr)) (packR r) vp := by
          rw [hvr_eq]
          have hmf : (mfderiv I6 I6 es.symm (packR r) vp : Model 6) =
              fderiv ℝ (es.symm.trans cpr) (packR r) vp := by
            simp only [mfderiv, hmd_s, ↓reduceIte, writtenInExtChartAt, extChartAt,
              OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, Function.id_comp,
              Set.range_id, fderivWithin_univ]; rfl
          rw [hmf]
          have hev' : (es.symm.trans cpr : Model 6 → Model 6) =ᶠ[nhds (packR r)]
              trM m g0 (true != spr) := hev.mono fun z hz => by
            simpa only [es, cpr, hbpr] using hz
          rw [hev'.fderiv_eq]
        have hcpr_eq : cpr pr = trM m g0 (true != spr) (packR r) := by
          have h0 : ((mCh m bs true).symm.trans (mCh m bpr spr)) (packR r) =
              trM m g0 (true != spr) (packR r) := hev.self_of_nhds
          rw [← hbpr] at h0; change cpr (es.symm (packR r)) = _ at h0
          rwa [← hι_Chart r] at h0
        have hwz : ∀ (θ : ℝ) (k : ℤ), wFm m s (θ + (k : ℝ)) = wFm m s θ := by
          intro θ k; induction k using Int.induction_on with
          | zero => simp
          | succ n ih =>
            push_cast; rw [show θ + ((n : ℝ) + 1) = (θ + (n : ℝ)) + 1 by ring,
              wFm_pr m s]; simpa using ih
          | pred n ih =>
            push_cast; rw [← wFm_pr m s (θ + (-(n : ℝ) - 1)),
              show θ + (-(n : ℝ) - 1) + 1 = θ + (-(n : ℝ)) by ring]; simpa using ih
        have hin : (gFm m s).inner pr vr vr =
            bDg m (wFm m s) (cpr pr) (vr : Model 6) (vr : Model 6) := by
          simp only [gFm, mkD]; rfl
        rw [hin, hvr_model, hcpr_eq, diagBilin_apply,
          fd_tM m hwz g0 (true != spr) (fun hb => hsph (bne_iff_ne.mp hb))]
        have hp0 : packR r 0 = -bet m * s.1 := by simp [packR, pk6]
        have hws : wFm m s (packR r 0) = umin := by rw [hp0]; simpa using hu_min s 0
        rw [Fin.sum_univ_six]
        simp only [vp, PiLp.add_apply, PiLp.smul_apply, es6, smul_eq_mul, Fin.isValue, Fin.reduceEq,
          ↓reduceIte, mul_zero, mul_one, add_zero, zero_add,
          dBs, hp0]
        have he1 : -2 * lam m * (-bet m * s.1) = 2 * (alp m * s.1) := by
          linear_combination 2 * s.1 * hbl
        have he2 : 2 * lam m * (-bet m * s.1) = -2 * (alp m * s.1) := by
          linear_combination -2 * s.1 * hbl
        rw [hp0] at hws; rw [hws, he1, he2]; ring
      let wcoord : Model 6 := fderiv ℝ (fun u => eq₀ (e (ι u))) r v
      have hw_0345 : ∀ l : Fin 6, l ≠ 1 → l ≠ 2 → wcoord l = 0 := by
        intro l hl1 hl2; let qr := e (ι r); let cqr := chartAt (Model 6) qr
        have hT2 := (iso_mSl m s t e he hesym hiso (ι r) (hι_mem r)).2
        have hqr_m : cqr qr ∈ (cqr.symm.trans eq₀).source :=
          ⟨cqr.map_source (mem_chart_source _ qr), by
            change cqr.symm (cqr qr) ∈ eq₀.source
            rw [cqr.left_inv (mem_chart_source _ qr)]; exact hre⟩
        rcases chart_mem_atlas (Model 6) qr with ⟨bqr, sqr, hbqr⟩
        have hqr_m' : cqr qr ∈ ((mCh m bqr sqr).symm.trans
            (mCh m bq₀ sq₀)).source := by simpa only [cqr, eq₀, hbqr, hbq₀] using hqr_m
        rcases ex_tM m bqr bq₀ sqr sq₀ hqr_m' with ⟨gt0, hspht, hevt⟩
        have htr_T2 : ∀ (y : Model 6), (∀ a : Fin 6, a ≠ 1 → a ≠ 2 → y a = 0) →
            fderiv ℝ (trM m gt0 (sqr != sq₀)) (cqr qr) y l = 0 := by
          intro y hy
          have hys : y = y 1 • (esg 1 1 : Model 6) +
              y 2 • (esg 2 1 : Model 6) := by
            ext a; fin_cases a <;> simp [hy 0 (by simp) (by simp),
              hy 3 (by simp) (by simp), hy 4 (by simp) (by simp), hy 5 (by simp) (by simp)]
          rw [hys, map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
            smul_eq_mul, smul_eq_mul]
          have hlin : ∀ (idx : Fin 6), (idx = 1 ∨ idx = 2) →
              fderiv ℝ (trM m gt0 (sqr != sq₀)) (cqr qr)
                (esg idx 1) l = 0 := by
            intro idx hidx
            let cur : ℝ → Model 6 := fun τ =>
              trM m gt0 (sqr != sq₀) (cqr qr + τ • esg idx 1)
            have hconst : ∀ τ : ℝ, cur τ l = trM m gt0 (sqr != sq₀) (cqr qr) l := fun τ => by
              have hsp_eq : uSp (cqr qr + τ • (esg idx 1 : Model 6)) =
                  uSp (cqr qr) := by
                ext j; rcases hidx with rfl | rfl <;> fin_cases j <;> simp [uSp]
              have h0_eq : (cqr qr + τ • (esg idx 1 : Model 6)) 0 =
                  cqr qr 0 := by rcases hidx with rfl | rfl <;> simp
              fin_cases l
              · change (cqr qr + τ • (esg idx 1 : Model 6)) 0 + (gt0.1 : ℝ) =
                  cqr qr 0 + (gt0.1 : ℝ)
                rw [h0_eq]
              · exact absurd rfl hl1
              · exact absurd rfl hl2
              · simp [cur, trM, pk6, hsp_eq]
              · simp [cur, trM, pk6, hsp_eq]
              · simp [cur, trM, pk6, hsp_eq]
            have hd1 : HasDerivAt (fun τ : ℝ => cur τ l) (fderiv ℝ (trM m gt0 (sqr != sq₀)) (cqr qr)
                  (esg idx 1) l) 0 := by
              have hct := contDiffAt_transMap m gt0 (sqr != sq₀) (z := cqr qr)
                (fun hb => hspht (bne_iff_ne.mp hb))
              have hda : HasDerivAt (fun τ : ℝ => cqr qr + τ •
                  (esg idx 1 : Model 6)) (esg idx 1) 0 := by
                simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
                  (esg idx 1 : Model 6)).const_add (cqr qr)
              have h0p : cqr qr + (0 : ℝ) • (esg idx 1 : Model 6) = cqr qr := by simp
              have hf0 : HasFDerivAt (fun z : Model 6 => trM m gt0 (sqr != sq₀) z l) ((epr l).comp
                    (fderiv ℝ (trM m gt0 (sqr != sq₀)) (cqr qr)))
                  (cqr qr + (0 : ℝ) • (esg idx 1 : Model 6)) :=
                h0p.symm ▸ ((epr l).hasFDerivAt.comp (cqr qr)
                  (hct.differentiableAt (by simp)).hasFDerivAt)
              exact hf0.comp_hasDerivAt 0 hda
            have hd2 : HasDerivAt (fun τ : ℝ => cur τ l) 0 0 := by
              simp only [hconst]; exact hasDerivAt_const _ _
            exact hd1.unique hd2
          rw [hlin 1 (Or.inl rfl), hlin 2 (Or.inr rfl), mul_zero, mul_zero, add_zero]
        let cpr := chartAt (Model 6) (ι r)
        have hpr_m : packR r ∈ (es.symm.trans cpr).source :=
          ⟨hpack_tgt r hrd, by
            change es.symm (packR r) ∈ cpr.source
            rw [← hι_Chart r]; exact mem_chart_source (Model 6) (ι r)⟩
        rcases chart_mem_atlas (Model 6) (ι r) with ⟨bpr, spr, hbpr⟩
        have hpr_m' : packR r ∈ ((mCh m bs true).symm.trans
            (mCh m bpr spr)).source := by simpa only [es, cpr, hbpr] using hpr_m
        rcases ex_tM m bs bpr true spr hpr_m' with ⟨gs0, _, hevs⟩
        let u1 : Model 6 := fderiv ℝ (fun u => cpr (ι u)) r v
        have hu1_12 : ∀ a : Fin 6, a ≠ 1 → a ≠ 2 → u1 a = 0 := by
          intro a ha1 ha2
          have hev_cpr : (fun u => cpr (ι u)) =ᶠ[nhds r]
              fun u => trM m gs0 (true != spr) (packR u) := by
            have hpre := hpack_sm.continuous.continuousAt.preimage_mem_nhds hevs
            filter_upwards [hpre] with u hu
            have hu' : ((mCh m bs true).symm.trans (mCh m bpr spr)) (packR u) =
                trM m gs0 (true != spr) (packR u) := hu
            rw [← hbpr] at hu'; change cpr (es.symm (packR u)) = _ at hu'
            rwa [← hι_Chart u] at hu'
          have hconst : ∀ u : ℝ × ℝ, trM m gs0 (true != spr) (packR u) a =
              trM m gs0 (true != spr) (packR r) a := fun u => by
            have hsp_eq : uSp (packR u) = 0 := by ext j; fin_cases j <;> simp [packR, pk6, uSp]
            have hsp_r : uSp (packR r) = 0 := by ext j; fin_cases j <;> simp [packR, pk6, uSp]
            fin_cases a
            · simp [trM, pk6, solAct, uSl, packR]
            · exact absurd rfl ha1
            · exact absurd rfl ha2
            · simp [trM, pk6, hsp_eq, hsp_r]
            · simp [trM, pk6, hsp_eq, hsp_r]
            · simp [trM, pk6, hsp_eq, hsp_r]
          have hf0 : fderiv ℝ (fun u => cpr (ι u)) r =
              fderiv ℝ (fun u => trM m gs0 (true != spr) (packR u)) r := hev_cpr.fderiv_eq
          have hpa : HasFDerivAt (fun u => trM m gs0 (true != spr) (packR u) a)
              (0 : ℝ × ℝ →L[ℝ] ℝ) r := by
            simp only [hconst]; exact hasFDerivAt_const _ _
          have hdiff_cpr : DifferentiableAt ℝ (fun u => cpr (ι u)) r :=
            (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_chart (I := I6)
                (n := ↑(⊤ : ℕ∞)) (x := ι r)).contMDiffAt
                (cpr.open_source.mem_nhds (mem_chart_source _ (ι r)))).comp r
                (hι_sm r hrd))).differentiableAt (by simp)
          have hpa' : HasFDerivAt (fun u => cpr (ι u) a)
              ((epr a).comp (fderiv ℝ (fun u => cpr (ι u)) r))
              r :=
            (epr a).hasFDerivAt.comp r hdiff_cpr.hasFDerivAt
          have hpa'' := hpa.congr_of_eventuallyEq (hev_cpr.mono fun u hu =>
            show cpr (ι u) a = trM m gs0 (true != spr) (packR u) a from
              congrArg (fun z : Model 6 => z a) hu)
          exact congrArg (fun M => M v) (hpa'.unique hpa'')
        let Fe : Model 6 → Model 6 := fun x => cqr (e (cpr.symm x))
        have hu1_span : u1 = u1 1 • (esg 1 1 : Model 6) +
            u1 2 • (esg 2 1 : Model 6) := by
          ext a; fin_cases a <;> simp [hu1_12 0 (by simp) (by simp),
            hu1_12 3 (by simp) (by simp), hu1_12 4 (by simp) (by simp),
            hu1_12 5 (by simp) (by simp)]
        let u2 : Model 6 := fderiv ℝ Fe (cpr (ι r)) u1
        have hu2_12 : ∀ a : Fin 6, a ≠ 1 → a ≠ 2 → u2 a = 0 := fun a ha1 ha2 => by
          change fderiv ℝ Fe (cpr (ι r)) u1 a = 0
          rw [hu1_span, map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply,
            PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
            hT2 1 (Or.inl rfl) a ha1 ha2, hT2 2 (Or.inr rfl) a ha1 ha2,
            mul_zero, mul_zero, add_zero]
        have hev_all : (fun u => eq₀ (e (ι u))) =ᶠ[nhds r]
            fun u => trM m gt0 (sqr != sq₀) (Fe (cpr (ι u))) := by
          have hιc := (hι_sm r hrd).continuousAt
          have h1 : ∀ᶠ u in nhds r, ι u ∈ cpr.source :=
            hιc.preimage_mem_nhds (cpr.open_source.mem_nhds (mem_chart_source _ (ι r)))
          have h2 : ∀ᶠ u in nhds r, e (ι u) ∈ cqr.source :=
            (e.continuous.continuousAt.comp hιc).preimage_mem_nhds
              (cqr.open_source.mem_nhds (mem_chart_source _ qr))
          have heιc : ContinuousAt (fun u => e (ι u)) r := e.continuous.continuousAt.comp hιc
          have h3 : ∀ᶠ u in nhds r, (cqr.symm.trans eq₀) (cqr (e (ι u))) =
                trM m gt0 (sqr != sq₀) (cqr (e (ι u))) :=
            have hq1 : {z | (cqr.symm.trans eq₀) z = trM m gt0 (sqr != sq₀) z} ∈ nhds (cqr qr) :=
              hevt.mono fun z hz => by simpa only [cqr, eq₀, hbqr, hbq₀] using hz
            heιc.preimage_mem_nhds
              ((cqr.continuousAt (mem_chart_source _ qr)).preimage_mem_nhds hq1)
          filter_upwards [h1, h2, h3] with u hu1 hu2 hu3; simp only [Fe, cpr.left_inv hu1]
          have htr : (cqr.symm.trans eq₀) (cqr (e (ι u))) = eq₀ (e (ι u)) := by
            simp only [OpenPartialHomeomorph.trans_apply, cqr.left_inv hu2]
          exact htr.symm.trans hu3
        have hd_cpr : DifferentiableAt ℝ (fun u => cpr (ι u)) r := (contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_chart (I := I6) (n := ↑(⊤ : ℕ∞)) (x := ι r)).contMDiffAt
              (cpr.open_source.mem_nhds (mem_chart_source _ (ι r)))).comp r
              (hι_sm r hrd))).differentiableAt (by simp)
        have hd_Fe : DifferentiableAt ℝ Fe (cpr (ι r)) := (contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_chart (I := I6) (n := ↑(⊤ : ℕ∞)) (x := qr)).contMDiffAt
              (cqr.open_source.mem_nhds (by
                change e (cpr.symm (cpr (ι r))) ∈ cqr.source
                rw [cpr.left_inv (mem_chart_source _ (ι r))]
                exact mem_chart_source _ qr))).comp
              (cpr (ι r)) (he.contMDiffAt.comp (cpr (ι r)) ((contMDiffOn_chart_symm (I := I6)
                  (n := ↑(⊤ : ℕ∞)) (x := ι r)).contMDiffAt
                  (cpr.open_target.mem_nhds
                    (cpr.map_source (mem_chart_source _ (ι r)))))))).differentiableAt (by simp)
        have hFe0 : Fe (cpr (ι r)) = cqr qr := by
          simp only [Fe, cpr.left_inv (mem_chart_source _ (ι r)), qr]
        have hd_tr : DifferentiableAt ℝ (trM m gt0 (sqr != sq₀)) (Fe (cpr (ι r))) :=
          hFe0.symm ▸ (contDiffAt_transMap m gt0 (sqr != sq₀)
            (fun hb => hspht (bne_iff_ne.mp hb))).differentiableAt (by simp)
        have hch : fderiv ℝ (fun u => eq₀ (e (ι u))) r v =
            fderiv ℝ (trM m gt0 (sqr != sq₀)) (cqr qr) u2 := by
          rw [hev_all.fderiv_eq]
          have hc := (hd_tr.hasFDerivAt.comp r (hd_Fe.hasFDerivAt.comp r hd_cpr.hasFDerivAt)).fderiv
          change fderiv ℝ ((trM m gt0 (sqr != sq₀)) ∘ Fe ∘ fun u => cpr (ι u)) r v = _
          rw [hc, hFe0]; rfl
        change fderiv ℝ (fun u => eq₀ (e (ι u))) r v l = 0; rw [hch]; exact htr_T2 u2 hu2_12
      have hrhs_norm : (gFm m t).inner (e (ι r)) (mfderiv I6 I6 e (ι r) vr) (mfderiv I6 I6 e (ι r)
            vr) =
          umin * (exp (2 * (alp m * t.1)) * (fderiv ℝ ψ r v).1 ^ 2 +
            exp (-2 * (alp m * t.1)) * (fderiv ℝ ψ r v).2 ^ 2) := by
        let wv := mfderiv I6 I6 e (ι r) vr
        have hmw : (show Model 6 from mfderiv I6
            I6 eq₀ (e (ι r)) wv) = wcoord := by
          have hd1 := ((contMDiffOn_chart (I := I6) (n := ↑(⊤ : ℕ∞)) (x := e (ι r₀))).contMDiffAt
            (eq₀.open_source.mem_nhds hre)).mdifferentiableAt (by simp)
          have hd2 := (he.contMDiffAt (x := ι r)).mdifferentiableAt (by simp)
          have hd3 := (hι_sm r hrd).mdifferentiableAt (by simp)
          have hc1 := mfderiv_comp r hd1 (hd2.comp r hd3); have hc2 := mfderiv_comp r hd2 hd3
          rw [hc2] at hc1; have happ := congrArg (fun M => (show Model 6 from M v)) hc1
          rw [mfderiv_eq_fderiv] at happ; exact happ.symm
        have hnorm := rNm_ch m (wFm m t) (wFm_sm m t)
          (wFm_pr m t) (wFm_ps m t) (e (ι r₀)) (e (ι r)) hre wv
        have hsq_in : (gFm m t).inner (e (ι r)) wv wv = wFm m t (eq₀ (e (ι r)) 0) *
              ∑ i : Fin 6, wcoord i ^ 2 * dBs m (eq₀ (e (ι r))) i := by
          have hnn1 : 0 ≤ (gFm m t).inner (e (ι r)) wv wv := by
            by_cases hw0 : wv = 0
            · rw [hw0, map_zero]
            · exact ((gFm m t).toRiemannianMetric.pos _ _ hw0).le
          have hnn2 : 0 ≤ wFm m t (eq₀ (e (ι r)) 0) *
              ∑ i : Fin 6, wcoord i ^ 2 * dBs m (eq₀ (e (ι r))) i :=
            mul_nonneg (wFm_ps m t _).le
              (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (dBp m _ i).le)
          have hsq := congrArg (· ^ 2) hnorm
          change (sqrt ((gFm m t).inner (e (ι r)) wv wv)) ^ 2 = _ at hsq
          rw [sq_sqrt hnn1, sq_sqrt (by
            simpa only [show (mfderiv I6 I6 (chartAt (Model 6) (e (ι r₀))) (e (ι r)) wv :
              Model 6) = wcoord from hmw] using hnn2)] at hsq
          simpa only [show (mfderiv I6 I6 (chartAt (Model 6) (e (ι r₀))) (e (ι r)) wv :
            Model 6) = wcoord from hmw] using hsq
        have hψ_fd : fderiv ℝ ψ r v = (exp ((-k₀ : ℤ) * lam m) * wcoord 1,
             exp (-((-k₀ : ℤ) * lam m)) * wcoord 2) := by
          have hd_c : HasFDerivAt (fun u => eq₀ (e (ι u)))
              (fderiv ℝ (fun u => eq₀ (e (ι u))) r) r :=
            (hcr.differentiableAt (by norm_num)).hasFDerivAt
          have hd1 := ((epr 1).hasFDerivAt.comp r hd_c).const_mul (exp ((-k₀ : ℤ) * lam m))
          have hd2 := ((epr 2).hasFDerivAt.comp r hd_c).const_mul (exp (-((-k₀ : ℤ) * lam m)))
          exact congrArg (fun M => M v) (hd1.prodMk hd2).fderiv
        rw [hsq_in, hθr, hu_min t k₀, Fin.sum_univ_six,
          hw_0345 0 (by simp) (by simp), hw_0345 3 (by simp) (by simp),
          hw_0345 4 (by simp) (by simp), hw_0345 5 (by simp) (by simp), hψ_fd]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_add,
          add_zero, dBs, Fin.isValue, hθr]
        congr 1
        have he1 : exp (2 * (alp m * t.1)) * (exp ((-k₀ : ℤ) * lam m) * wcoord 1) ^ 2 =
            wcoord 1 ^ 2 * exp (-2 * lam m * (-bet m * t.1 + (k₀ : ℝ))) := by
          rw [mul_pow, ← mul_assoc, ← exp_nat_mul, ← exp_add, mul_comm _ (wcoord 1 ^ 2)]
          congr 2; push_cast; linear_combination -2 * t.1 * hbl
        have he2 : exp (-2 * (alp m * t.1)) * (exp (-((-k₀ : ℤ) * lam m)) * wcoord 2) ^ 2 =
            wcoord 2 ^ 2 * exp (2 * lam m * (-bet m * t.1 + (k₀ : ℝ))) := by
          rw [mul_pow, ← mul_assoc, ← exp_nat_mul, ← exp_add, mul_comm _ (wcoord 2 ^ 2)]
          congr 2; push_cast; linear_combination 2 * t.1 * hbl
        rw [he1, he2]
      have heq_in := hiso (ι r) vr vr; rw [hlhs_norm, hrhs_norm] at heq_in
      exact (mul_left_cancel₀ humin0.ne' heq_in).symm
    exact ⟨ψ, hψ_sm, hψ_sol, hψ_iso⟩
  choose ψ hψ_sm hψ_sol hψ_iso using hlift
  have hψ_fderiv_const : ∀ r₀ : ℝ × ℝ, ∀ᶠ r in nhds r₀, fderiv ℝ (ψ r₀) r = fderiv ℝ (ψ r₀) r₀ := by
    intro r₀
    let St : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (exp (alp m * t.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (exp (-(alp m * t.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    let St_inv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (exp (-(alp m * t.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (exp (alp m * t.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    let Ss : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (exp (alp m * s.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (exp (-(alp m * s.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    let Ss_inv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (exp (-(alp m * s.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (exp (alp m * s.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hSs_id : ∀ r, Ss_inv (Ss r) = r := fun r => by
      refine Prod.ext ?_ ?_ <;> simp only [Ss, Ss_inv, ContinuousLinearMap.prod_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
          ← mul_assoc, ← exp_add, neg_add_cancel, add_neg_cancel, exp_zero, one_mul]
    have hSt_id : ∀ r, St_inv (St r) = r := fun r => by
      refine Prod.ext ?_ ?_ <;> simp only [St, St_inv, ContinuousLinearMap.prod_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
          ← mul_assoc, ← exp_add, neg_add_cancel, add_neg_cancel, exp_zero, one_mul]
    let Ψ : ℝ × ℝ → ℝ × ℝ := fun u => St (ψ r₀ (Ss_inv u)); let u₀ : ℝ × ℝ := Ss r₀
    have hΨ_ev_sm : ∀ᶠ u in nhds u₀, ContDiffAt ℝ 3 Ψ u := by
      have h0 : ∀ᶠ w in nhds (Ss_inv u₀), ContDiffAt ℝ 3 (ψ r₀) w := by
        rw [show Ss_inv u₀ = r₀ from hSs_id r₀]; exact ev_c3 (hψ_sm r₀)
      exact (Ss_inv.continuous.continuousAt.eventually h0).mono fun u hu =>
        St.contDiff.contDiffAt.comp u (hu.comp u Ss_inv.contDiff.contDiffAt)
    have hΨ_ev_iso : ∀ᶠ u in nhds u₀, ∀ v : ℝ × ℝ,
        (fderiv ℝ Ψ u v).1 ^ 2 + (fderiv ℝ Ψ u v).2 ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by
      have h0 : ∀ᶠ w in nhds (Ss_inv u₀),
          (∀ v : ℝ × ℝ, exp (2 * (alp m * t.1)) * (fderiv ℝ (ψ r₀) w v).1 ^ 2 +
            exp (-2 * (alp m * t.1)) * (fderiv ℝ (ψ r₀) w v).2 ^ 2 =
            exp (2 * (alp m * s.1)) * v.1 ^ 2 + exp (-2 * (alp m * s.1)) * v.2 ^ 2) ∧
          ContDiffAt ℝ 3 (ψ r₀) w := by
        rw [show Ss_inv u₀ = r₀ from hSs_id r₀]
        exact Filter.inter_mem (hψ_iso r₀) (ev_c3 (hψ_sm r₀))
      filter_upwards [Ss_inv.continuous.continuousAt.eventually h0] with u ⟨hiso_u, hsm_u⟩ v
      have hfd : fderiv ℝ Ψ u v = St (fderiv ℝ (ψ r₀) (Ss_inv u) (Ss_inv v)) := by
        have hc : HasFDerivAt Ψ (St.comp ((fderiv ℝ (ψ r₀) (Ss_inv u)).comp Ss_inv)) u :=
          St.hasFDerivAt.comp u
            ((hsm_u.differentiableAt (by norm_num)).hasFDerivAt.comp u Ss_inv.hasFDerivAt)
        rw [hc.fderiv]; rfl
      rw [hfd]; have hspec := hiso_u (Ss_inv v)
      have hexp2 : ∀ (c x : ℝ), (exp c * x) ^ 2 = exp (2 * c) * x ^ 2 := fun c x => by
        rw [mul_pow, ← exp_nat_mul]; push_cast; rfl
      have he1 : exp (2 * (alp m * s.1)) * (exp (-(alp m * s.1)) * v.1) ^ 2 =
          v.1 ^ 2 := by
        rw [hexp2, ← mul_assoc, ← exp_add, show 2 * (alp m * s.1) +
          2 * -(alp m * s.1) = 0 by ring, exp_zero, one_mul]
      have he2 : exp (-2 * (alp m * s.1)) * (exp (alp m * s.1) * v.2) ^ 2 =
          v.2 ^ 2 := by
        rw [hexp2, ← mul_assoc, ← exp_add, show -2 * (alp m * s.1) +
          2 * (alp m * s.1) = 0 by ring, exp_zero, one_mul]
      have hst1 : (St (fderiv ℝ (ψ r₀) (Ss_inv u) (Ss_inv v))).1 ^ 2 =
          exp (2 * (alp m * t.1)) * (fderiv ℝ (ψ r₀) (Ss_inv u) (Ss_inv v)).1 ^ 2 :=
        hexp2 _ _
      have hst2 : (St (fderiv ℝ (ψ r₀) (Ss_inv u) (Ss_inv v))).2 ^ 2 =
          exp (-2 * (alp m * t.1)) * (fderiv ℝ (ψ r₀) (Ss_inv u) (Ss_inv v)).2 ^ 2 := by
        refine (hexp2 _ _).trans ?_; congr 2; ring
      rw [hst1, hst2, hspec]
      exact (congrArg₂ (· + ·) he1 he2)
    rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hΨ_ev_sm hΨ_ev_iso.eventually_nhds) with
      ⟨ρ, hρ, hball⟩
    have hdΨ_const : ∀ u ∈ ball u₀ ρ, fderiv ℝ Ψ u = fderiv ℝ Ψ u₀ := by
      intro u hu
      have hdiffOn : DifferentiableOn ℝ (fderiv ℝ Ψ) (ball u₀ ρ) := fun w hw => by
        have hbw : ContDiffAt ℝ 3 Ψ w := (hball hw).1
        exact ((hbw.fderiv_right (m := 1)
          (by norm_num)).differentiableAt one_ne_zero).differentiableWithinAt
      have hzero : ∀ w ∈ ball u₀ ρ,
          fderivWithin ℝ (fderiv ℝ Ψ) (ball u₀ ρ) w = 0 := fun w hw => by
        rw [fderivWithin_of_isOpen isOpen_ball hw]; exact fd2_zero (hball hw).1 (hball hw).2
      exact (convex_ball u₀ ρ).is_const_of_fderivWithin_eq_zero hdiffOn hzero hu (mem_ball_self hρ)
    have hpre_r : ∀ᶠ r in nhds r₀, Ss r ∈ ball u₀ ρ ∧ ContDiffAt ℝ 3 (ψ r₀) r :=
      Filter.inter_mem (Ss.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds u₀ hρ))
        (ev_c3 (hψ_sm r₀))
    have hrecover : ∀ r, ContDiffAt ℝ 3 (ψ r₀) r →
        fderiv ℝ (ψ r₀) r = St_inv.comp ((fderiv ℝ Ψ (Ss r)).comp Ss) := fun r hsm => by
      have hc := St.hasFDerivAt.comp (Ss r)
        (((hSs_id r).symm ▸ (hsm.differentiableAt (by norm_num)).hasFDerivAt).comp (Ss r)
          Ss_inv.hasFDerivAt)
      refine ContinuousLinearMap.ext fun w => ?_
      have hw := congrArg (fun M => St_inv (M (Ss w))) hc.fderiv
      simp only [coe_comp, Function.comp_apply, hSt_id, hSs_id] at hw; exact hw.symm
    filter_upwards [hpre_r] with r ⟨hrb, hsm⟩
    rw [hrecover r hsm, hdΨ_const (Ss r) hrb, ← hrecover r₀ ((hψ_sm r₀).of_le (by norm_cast))]
  let A : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := fun r => fderiv ℝ (ψ r) r
  have hloc_diff : ∀ r₁ r₂ : ℝ × ℝ,
      (∀ᶠ r in nhds r₁, (e (ι r)).1 = sMk m (-bet m * t.1, (ψ r₁ r).1, (ψ r₁ r).2) ∧
        (e (ι r)).1 = sMk m (-bet m * t.1, (ψ r₂ r).1, (ψ r₂ r).2)) →
      ContinuousAt (ψ r₁) r₁ → ContinuousAt (ψ r₂) r₁ →
      ∃ p1 q1 : ℤ, ∀ᶠ r in nhds r₁, ψ r₂ r = ψ r₁ r + lVc m p1 q1 := by
    intro r₁ r₂ hboth hc1 hc2
    have hclose : ∀ᶠ r in nhds r₁, dist (ψ r₂ r - ψ r₁ r) (ψ r₂ r₁ - ψ r₁ r₁) < (1 / 4 : ℝ) :=
      Metric.tendsto_nhds.mp (hc2.sub hc1) (1 / 4) (by norm_num)
    have h0 := hboth.self_of_nhds
    rcases Quotient.exact (s := sRl m) (h0.1.symm.trans h0.2) with ⟨⟨k0, p0, q0⟩, hact0⟩
    have hk0 : k0 = 0 := by
      have := congrArg Prod.fst hact0; simp only [solAct] at this
      exact Int.cast_injective (α := ℝ) (by rw [Int.cast_zero]; linarith)
    subst hk0
    have hdiff0 : ψ r₂ r₁ - ψ r₁ r₁ = lVc m p0 q0 := by
      simp only [solAct, Int.cast_zero, zero_mul, neg_zero, exp_zero, one_mul] at hact0; ext
      · have := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hact0; dsimp at this ⊢; linarith
      · have := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hact0; dsimp at this ⊢; linarith
    refine ⟨p0, q0, ?_⟩
    filter_upwards [hboth, hclose] with r ⟨h1, h2⟩ hcl
    rcases Quotient.exact (s := sRl m) (h1.symm.trans h2) with ⟨⟨k, p1, q1⟩, hact⟩
    have hk : k = 0 := by
      have := congrArg Prod.fst hact; simp only [solAct] at this
      exact Int.cast_injective (α := ℝ) (by rw [Int.cast_zero]; linarith)
    subst hk
    have hdiffr : ψ r₂ r - ψ r₁ r = lVc m p1 q1 := by
      simp only [solAct, Int.cast_zero, zero_mul, neg_zero, exp_zero, one_mul] at hact; ext
      · have := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hact; dsimp at this ⊢; linarith
      · have := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hact; dsimp at this ⊢; linarith
    rw [hdiffr, hdiff0, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hcl
    have hlat_sub : lVc m (p1 - p0) (q1 - q0) = lVc m p1 q1 - lVc m p0 q0 := by
      unfold lVc lLn; push_cast; ext <;> dsimp <;> ring1
    have hlt1 : (lVc m (p1 - p0) (q1 - q0)).1 ^ 2 +
        (lVc m (p1 - p0) (q1 - q0)).2 ^ 2 < 1 := by
      rw [hlat_sub]; dsimp only [Prod.fst_sub, Prod.snd_sub]
      nlinarith [sq_abs ((lVc m p1 q1).1 - (lVc m p0 q0).1),
        sq_abs ((lVc m p1 q1).2 - (lVc m p0 q0).2),
        abs_nonneg ((lVc m p1 q1).1 - (lVc m p0 q0).1),
        abs_nonneg ((lVc m p1 q1).2 - (lVc m p0 q0).2)]
    have hpq : p1 = p0 ∧ q1 = q0 := by
      by_contra hne
      have hor : p1 - p0 ≠ 0 ∨ q1 - q0 ≠ 0 := by
        by_cases hp : p1 = p0
        · exact Or.inr (sub_ne_zero.mpr fun hq => hne ⟨hp, hq⟩)
        · exact Or.inl (sub_ne_zero.mpr hp)
      linarith [latVec_norm_sq_ge_one m hor]
    rw [← hpq.1, ← hpq.2, ← hdiffr]; abel
  have hA_loc_const : IsLocallyConstant A := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro r₀
    filter_upwards [(hψ_sol r₀).eventually_nhds, hψ_fderiv_const r₀,
      ev_c3 (hψ_sm r₀)] with r hsol_r hfd_r hsm_r
    rcases hloc_diff r r₀ (Filter.inter_mem (hψ_sol r) hsol_r) (hψ_sm r).continuousAt
      hsm_r.continuousAt with ⟨p1, q1, hshift⟩
    have hfd_eq : fderiv ℝ (ψ r₀) r = fderiv ℝ (ψ r) r := by
      rw [EventuallyEq.fderiv_eq hshift]
      exact (((hψ_sm r).differentiableAt (by simp)).hasFDerivAt.add_const (lVc m p1 q1)).fderiv
    exact hfd_eq.symm.trans hfd_r
  let A₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := A (0, 0)
  have hA_eq : ∀ r : ℝ × ℝ, A r = A₀ := fun r =>
    hA_loc_const.apply_eq_of_preconnectedSpace r (0, 0)
  let q₀ : ℝ × ℝ := ψ (0, 0) (0, 0)
  let Gset : Set (ℝ × ℝ) :=
    { r | (e (ι r)).1 = sMk m (-bet m * t.1, q₀.1 + (A₀ r).1, q₀.2 + (A₀ r).2) }
  have hG_zero : ((0 : ℝ), (0 : ℝ)) ∈ Gset := by
    change (e (ι (0, 0))).1 = sMk m (-bet m * t.1, q₀.1 + (A₀ 0).1, q₀.2 + (A₀ 0).2)
    rw [map_zero, Prod.fst_zero, Prod.snd_zero, add_zero, add_zero]
    exact (hψ_sol (0, 0)).self_of_nhds
  have hG_closed : IsClosed Gset := by
    have hι_c : Continuous ι := ((oqm_s m).continuous.comp
        (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))).prodMk continuous_const
    exact isClosed_eq (continuous_fst.comp (e.continuous.comp hι_c)) ((oqm_s m).continuous.comp
        (continuous_const.prodMk ((continuous_const.add (continuous_fst.comp A₀.continuous)).prodMk
          (continuous_const.add (continuous_snd.comp A₀.continuous)))))
  have hG_open : IsOpen Gset := by
    rw [isOpen_iff_mem_nhds]; intro r₀ hr₀
    have hfd_A0 : ∀ᶠ r in nhds r₀, fderiv ℝ (ψ r₀) r = A₀ := by
      rw [← hA_eq r₀]; exact hψ_fderiv_const r₀
    rcases Metric.mem_nhds_iff.mp (Filter.inter_mem (hψ_sol r₀)
      (Filter.inter_mem hfd_A0 (ev_c3 (hψ_sm r₀)))) with ⟨ρ, hρ, hball⟩
    have haff : ∀ r ∈ ball r₀ ρ, ψ r₀ r - A₀ r = ψ r₀ r₀ - A₀ r₀ := by
      intro r hr
      have hdiffOn : DifferentiableOn ℝ (fun u => ψ r₀ u - A₀ u) (ball r₀ ρ) :=
        fun u hu => by
          have hbu : ContDiffAt ℝ 3 (ψ r₀) u := (hball hu).2.2
          exact ((hbu.differentiableAt (by norm_num)).sub
            A₀.differentiableAt).differentiableWithinAt
      have hzero : ∀ u ∈ ball r₀ ρ,
          fderivWithin ℝ (fun w => ψ r₀ w - A₀ w) (ball r₀ ρ) u = 0 := fun u hu => by
        rw [fderivWithin_of_isOpen isOpen_ball hu]
        have hbu : ContDiffAt ℝ 3 (ψ r₀) u := (hball hu).2.2
        have hd := ((hbu.differentiableAt (by norm_num)).hasFDerivAt.sub A₀.hasFDerivAt).fderiv
        change fderiv ℝ (ψ r₀ - ⇑A₀) u = 0; rw [hd, (hball hu).2.1, sub_self]
      exact (convex_ball r₀ ρ).is_const_of_fderivWithin_eq_zero hdiffOn hzero hr (mem_ball_self hρ)
    have h0_eq : sMk m (-bet m * t.1, (ψ r₀ r₀).1, (ψ r₀ r₀).2) =
        sMk m (-bet m * t.1, q₀.1 + (A₀ r₀).1, q₀.2 + (A₀ r₀).2) :=
      (hball (mem_ball_self hρ)).1.symm.trans hr₀
    rcases Quotient.exact (s := sRl m) h0_eq with ⟨⟨k, p1, q1⟩, hact⟩
    have hk : k = 0 := by
      have := congrArg Prod.fst hact; simp only [solAct] at this
      exact Int.cast_injective (α := ℝ) (by rw [Int.cast_zero]; linarith)
    subst hk; filter_upwards [ball_mem_nhds r₀ hρ] with r hr; change (e (ι r)).1 = _
    rw [(hball hr).1]; refine Quotient.sound (s := sRl m) ⟨(0, p1, q1), ?_⟩
    have har := haff r hr
    simp only [solAct, Int.cast_zero, add_zero, zero_mul, neg_zero, exp_zero, one_mul] at hact ⊢
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · have h1 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hact
      have h2 := congrArg Prod.fst har; dsimp at h1 h2 ⊢; linarith
    · have h1 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hact
      have h2 := congrArg Prod.snd har; dsimp at h1 h2 ⊢; linarith
  have hG_all : ∀ r : ℝ × ℝ, r ∈ Gset := fun r =>
    (IsClopen.eq_univ ⟨hG_closed, hG_open⟩ ⟨(0, 0), hG_zero⟩) ▸ Set.mem_univ r
  let r₁ : ℝ × ℝ := lVc m 0 1
  have hι_per : ι r₁ = ι (0, 0) := by
    refine Prod.ext ?_ rfl
    exact (Quotient.sound (s := sRl m) ⟨(0, 0, 1), by
      simp [solAct, r₁]⟩).symm
  have hsol_per : sMk m (-bet m * t.1, q₀.1, q₀.2) =
      sMk m (-bet m * t.1, q₀.1 + (A₀ r₁).1, q₀.2 + (A₀ r₁).2) := by
    have h1 : (e (ι (0, 0))).1 = sMk m (-bet m * t.1, q₀.1, q₀.2) := by
      have hz : (e (ι (0, 0))).1 = sMk m (-bet m * t.1, q₀.1 + (A₀ 0).1, q₀.2 + (A₀ 0).2) := hG_zero
      rwa [map_zero, Prod.fst_zero, Prod.snd_zero, add_zero, add_zero] at hz
    have h2 : (e (ι r₁)).1 = sMk m (-bet m * t.1, q₀.1 + (A₀ r₁).1, q₀.2 + (A₀ r₁).2) := hG_all r₁
    rw [hι_per] at h2; exact h1.symm.trans h2
  rcases Quotient.exact (s := sRl m) hsol_per with ⟨⟨k, p', q'⟩, hact⟩
  have hk : k = 0 := by
    have := congrArg Prod.fst hact; simp only [solAct] at this
    exact Int.cast_injective (α := ℝ) (by rw [Int.cast_zero]; linarith)
  subst hk
  have hA0_r1 : A₀ r₁ = lVc m p' q' := by
    simp only [solAct, Int.cast_zero, zero_mul, neg_zero, exp_zero, one_mul] at hact; ext
    · have := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hact; dsimp at this ⊢; linarith
    · have := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hact; dsimp at this ⊢; linarith
  have hquad_eq : lQd m (alp m * t.1) p' q' = lQd m (alp m * s.1) 0 1 := by
    have hiso0 := (hψ_iso (0, 0)).self_of_nhds r₁
    change exp (2 * (alp m * t.1)) * (A₀ r₁).1 ^ 2 +
        exp (-2 * (alp m * t.1)) * (A₀ r₁).2 ^ 2 = _ at hiso0
    rw [hA0_r1] at hiso0; exact hiso0
  have hpq_ne : p' ≠ 0 ∨ q' ≠ 0 := by
    by_contra hne
    have hp0 : p' = 0 := Classical.not_not.mp fun hp => hne (Or.inl hp)
    have hq0 : q' = 0 := Classical.not_not.mp fun hq => hne (Or.inr hq); subst hp0; subst hq0
    have hl0 : lQd m (alp m * t.1) 0 0 = 0 := by unfold lQd lVc lLn; simp
    have hpos : 0 < lQd m (alp m * s.1) 0 1 := by
      have hn : 1 ≤ r₁.1 ^ 2 + r₁.2 ^ 2 := latVec_norm_sq_ge_one m (Or.inr one_ne_zero); unfold lQd
      have he1 : 0 < exp (2 * (alp m * s.1)) := exp_pos _
      have he2 : 0 < exp (-2 * (alp m * s.1)) := exp_pos _
      by_cases h1 : r₁.1 = 0
      · have h2 : 0 < r₁.2 ^ 2 := by nlinarith
        nlinarith [mul_pos he2 h2, sq_nonneg r₁.1]
      · have h2 : 0 < r₁.1 ^ 2 := sq_pos_of_ne_zero h1; nlinarith [mul_pos he1 h2, sq_nonneg r₁.2]
    linarith
  have hat0 : 0 ≤ alp m * t.1 := mul_nonneg (alpha_pos hm).le t.2.1
  have hat1 : alp m * t.1 ≤ alp m := mul_le_of_le_one_right (alpha_pos hm).le t.2.2
  exact (lQ_mn hm hat0 hat1 hpq_ne).trans_eq hquad_eq
private lemma i_sym {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model n) M]
    [IsManifold (In n) ↑(⊤ : ℕ∞) M]
    {g h : SmoothMetric n M} (hgh : isometricMetrics g h) : isometricMetrics h g := by
  rcases hgh with ⟨e, he, hesym, hiso⟩; refine ⟨e.symm, hesym, he, fun q v w => ?_⟩
  have hinv_m : ∀ u : Model n, (mfderiv (In n) (In n) e (e.symm q) (mfderiv (In n) (In n)
          e.symm q u) : Model n) = u := fun u => by
    have hc := mfderiv_comp q (he.contMDiffAt.mdifferentiableAt (by simp))
      (hesym.contMDiffAt.mdifferentiableAt (by simp))
    have happ : (mfderiv (In n) (In n) e (e.symm q) (mfderiv (In n) (In n) e.symm q u) : Model n) =
        (mfderiv (In n) (In n)
          (e ∘ e.symm) q u : Model n) := congrArg (fun L => (L u : Model n)) hc.symm
    refine happ.trans ?_
    have hgen : ∀ (f : M → M), (∀ x, f x = x) → (mfderiv (In n) (In n)
          f q u : Model n) = u := by
      intro f hf; have hfeq : f = id := funext hf; subst hfeq; rw [mfderiv_id]; rfl
    exact hgen (e ∘ e.symm) e.apply_symm_apply
  have hgen2 : ∀ (q' : M), q' = q → ∀ (v1 w1 : Model n),
      v1 = v → w1 = w → h.inner q' v1 w1 = h.inner q v w := by
    rintro _ rfl _ _ rfl rfl; rfl
  exact ((hiso (e.symm q) _ _).trans
    (hgen2 (e (e.symm q)) (e.apply_symm_apply q) _ _ (hinv_m v) (hinv_m w))).symm
private lemma n_iso {m : ℕ} (hm : 1 ≤ m) {s t : Time} (hst : s ≠ t) :
    ¬ isometricMetrics (gFm m s) (gFm m t) := by
  intro hiso; have h1 := lQ_le hm s t hiso; have h2 := lQ_le hm t s (i_sym hiso)
  have heq : lQd m (alp m * s.1) 0 1 = lQd m (alp m * t.1) 0 1 := le_antisymm h2 h1
  have hap : 0 < alp m := alpha_pos hm; have hne : s.1 ≠ t.1 := fun h => hst (Subtype.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd heq (ne_of_gt (latQuad_zero_one_strictAnti hm
      (mul_nonneg hap.le s.2.1) (mul_lt_mul_of_pos_left hlt hap)
      (mul_le_of_le_one_right hap.le t.2.2)))
  · exact absurd heq (ne_of_lt (latQuad_zero_one_strictAnti hm
      (mul_nonneg hap.le t.2.1) (mul_lt_mul_of_pos_left hgt hap)
      (mul_le_of_le_one_right hap.le s.2.2)))
private lemma tr_le :
    ∀ {n : ℕ} (A H : Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, A i j = A j i) →
      (∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, v i * A i j * v j) →
      (∀ v : Fin n → ℝ, ∑ i, ∑ j, v i * H i j * v j ≤ 0) →
      ∑ i, ∑ j, A i j * H i j ≤ 0
  | 0, _, _, _, _, _ => by simp
  | n + 1, A, H, hAsym, hApsd, hHnsd => by
    have ha00_nn : 0 ≤ A 0 0 := by
      have h := hApsd (fun i => if i = 0 then 1 else 0)
      rw [sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp),
        sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp)] at h
      simpa using h
    rcases eq_or_lt_of_le ha00_nn with ha00 | ha00
    · have ha0i : ∀ i : Fin n, A 0 i.succ = 0 := fun i => by
        by_contra hne
        let t : ℝ := -(A i.succ i.succ + 1) / (2 * A 0 i.succ)
        let v : Fin (n + 1) → ℝ := fun k =>
          if k = 0 then t else if k = i.succ then 1 else 0
        have h := hApsd v
        have hval : (∑ a, ∑ b, v a * A a b * v b) = 2 * t * A 0 i.succ + A i.succ i.succ := by
          have hrow : ∀ a : Fin (n + 1),
              (∑ b, v a * A a b * v b) = v a * A a 0 * t + v a * A a i.succ := fun a => by
            rw [Fin.sum_univ_succ]
            have htail : (∑ b : Fin n, v a * A a b.succ * v b.succ) = v a * A a i.succ := by
              rw [sum_eq_single i (fun b _ hbi => by
                  simp [v, Fin.succ_ne_zero, Fin.succ_inj.not.mpr hbi])
                (fun hi => absurd (mem_univ i) hi)]
              simp [v, Fin.succ_ne_zero]
            rw [htail]; simp [v]
          simp only [hrow, sum_add_distrib, Fin.sum_univ_succ]
          have ht1 : (∑ a : Fin n, v a.succ * A a.succ 0 * t) = A i.succ 0 * t := by
            rw [sum_eq_single i (fun a _ hai => by
                simp [v, Fin.succ_ne_zero, Fin.succ_inj.not.mpr hai])
              (fun hi => absurd (mem_univ i) hi)]
            simp [v, Fin.succ_ne_zero]
          have ht2 : (∑ a : Fin n, v a.succ * A a.succ i.succ) = A i.succ i.succ := by
            rw [sum_eq_single i (fun a _ hai => by
                simp [v, Fin.succ_ne_zero, Fin.succ_inj.not.mpr hai])
              (fun hi => absurd (mem_univ i) hi)]
            simp [v, Fin.succ_ne_zero]
          rw [ht1, ht2, hAsym i.succ 0, ← ha00]; simp [v]; ring
        rw [hval] at h
        have hcancel : 2 * t * A 0 i.succ = -(A i.succ i.succ + 1) := by simp only [t]; field_simp
        linarith
      let A' : Matrix (Fin n) (Fin n) ℝ := fun i j => A i.succ j.succ
      let H' : Matrix (Fin n) (Fin n) ℝ := fun i j => H i.succ j.succ
      have hih := tr_le A' H' (fun i j => hAsym i.succ j.succ)
        (fun w => by
          simpa [A', Fin.sum_univ_succ] using hApsd (Fin.cases 0 w))
        (fun w => by
          simpa [H', Fin.sum_univ_succ] using hHnsd (Fin.cases 0 w))
      have heq : (∑ a, ∑ b, A a b * H a b) = ∑ i, ∑ j, A' i j * H' i j := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← ha00, zero_mul, zero_add]
        simp only [ha0i, zero_mul, sum_const_zero, zero_add]; refine sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_succ, hAsym i.succ 0, ha0i i, zero_mul, zero_add]
      rw [heq]; exact hih
    · let S : Matrix (Fin n) (Fin n) ℝ :=
        fun i j => A i.succ j.succ - A i.succ 0 * A j.succ 0 / A 0 0
      let H' : Matrix (Fin n) (Fin n) ℝ := fun i j => H i.succ j.succ
      have ha_ne : A 0 0 ≠ 0 := ha00.ne'
      have hS_sym : ∀ i j, S i j = S j i := fun i j => by
        dsimp only [S]; rw [hAsym i.succ j.succ]; ring
      have hS_psd : ∀ w : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, w i * S i j * w j := fun w => by
        let s0 : ℝ := ∑ i : Fin n, A i.succ 0 * w i
        let v : Fin (n + 1) → ℝ := Fin.cases (-s0 / A 0 0) w; have hv := hApsd v
        have hident : (∑ a, ∑ b, v a * A a b * v b) = ∑ i, ∑ j, w i * S i j * w j := by
          simp only [Fin.sum_univ_succ, v, Fin.cases_zero, Fin.cases_succ]
          have hr1 : ∑ j : Fin n, (-s0 / A 0 0) * A 0 j.succ * w j = (-s0 / A 0 0) * s0 := by
            rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [hAsym 0 j.succ]; ring
          have hr2 : ∑ i : Fin n, w i * A i.succ 0 * (-s0 / A 0 0) = (-s0 / A 0 0) * s0 := by
            rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
          have hr3 : (∑ i : Fin n, ∑ j : Fin n, w i * S i j * w j) =
              (∑ i : Fin n, ∑ j : Fin n, w i * A i.succ j.succ * w j) - s0 ^ 2 / A 0 0 := by
            simp only [S, mul_sub, sub_mul, sum_sub_distrib]; congr 1
            simp only [s0, sq, sum_mul, mul_sum, Finset.sum_div]
            exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
              field_simp
          simp only [sum_add_distrib, hr1, hr2, hr3]; field_simp; ring
        rwa [hident] at hv
      have hH'_nsd : ∀ w : Fin n → ℝ, ∑ i, ∑ j, w i * H' i j * w j ≤ 0 := fun w => by
        simpa [H', Fin.sum_univ_succ] using hHnsd (Fin.cases 0 w)
      have h1 : (A 0 0)⁻¹ * (∑ a, ∑ b, A a 0 * H a b * A b 0) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ha00.le) (hHnsd fun a => A a 0)
      have h2 : ∑ i, ∑ j, S i j * H' i j ≤ 0 := tr_le S H' hS_sym hS_psd hH'_nsd
      have hdecomp : (∑ a, ∑ b, A a b * H a b) =
          (A 0 0)⁻¹ * (∑ a, ∑ b, A a 0 * H a b * A b 0) + ∑ i, ∑ j, S i j * H' i j := by
        have hL : (∑ a, ∑ b, A a b * H a b) = A 0 0 * H 0 0 +
            (∑ j : Fin n, A 0 j.succ * H 0 j.succ) + (∑ i : Fin n, A i.succ 0 * H i.succ 0) +
            ∑ i : Fin n, ∑ j : Fin n, A i.succ j.succ * H i.succ j.succ := by
          simp only [Fin.sum_univ_succ, sum_add_distrib]; ring
        have hR1 : (A 0 0)⁻¹ * (∑ a, ∑ b, A a 0 * H a b * A b 0) = A 0 0 * H 0 0 +
            (∑ j : Fin n, A 0 j.succ * H 0 j.succ) + (∑ i : Fin n, A i.succ 0 * H i.succ 0) +
            ∑ i : Fin n, ∑ j : Fin n, A i.succ 0 * A j.succ 0 / A 0 0 * H i.succ j.succ := by
          simp only [Fin.sum_univ_succ, mul_sum, sum_add_distrib, mul_add]
          have h0 : (A 0 0)⁻¹ * (A 0 0 * H 0 0 * A 0 0) = A 0 0 * H 0 0 := by field_simp
          have hc1 : (∑ j : Fin n, (A 0 0)⁻¹ * (A 0 0 * H 0 j.succ * A j.succ 0)) =
              ∑ j : Fin n, A 0 j.succ * H 0 j.succ :=
            sum_congr rfl fun j _ => by rw [hAsym 0 j.succ]; field_simp
          have hc2 : (∑ i : Fin n, (A 0 0)⁻¹ * (A i.succ 0 * H i.succ 0 * A 0 0)) =
              ∑ i : Fin n, A i.succ 0 * H i.succ 0 :=
            sum_congr rfl fun i _ => by field_simp
          have hc3 : (∑ i : Fin n, ∑ j : Fin n,
              (A 0 0)⁻¹ * (A i.succ 0 * H i.succ j.succ * A j.succ 0)) =
              ∑ i : Fin n, ∑ j : Fin n, A i.succ 0 * A j.succ 0 / A 0 0 * H i.succ j.succ :=
            sum_congr rfl fun i _ => sum_congr rfl fun j _ => by field_simp
          rw [h0, hc1, hc2, hc3]; ring
        have hR2 : (∑ i : Fin n, ∑ j : Fin n, S i j * H' i j) =
            (∑ i : Fin n, ∑ j : Fin n, A i.succ j.succ * H i.succ j.succ) -
            ∑ i : Fin n, ∑ j : Fin n, A i.succ 0 * A j.succ 0 / A 0 0 * H i.succ j.succ := by
          simp only [S, H', sub_mul, sum_sub_distrib]
        rw [hL, hR1, hR2]; ring
      linarith
private lemma lp_mx {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model n) M]
    [IsManifold (In n) ↑(⊤ : ℕ∞) M]
    (g : SmoothMetric n M) {u : M → ℝ}
    (hu : ContMDiff (In n) I1 ↑(⊤ : ℕ∞) u)
    {p : M} (hmax : ∀ q : M, u q ≤ u p) :
    laplacian g p u ≤ 0 := by
  let e := chartAt (Model n) p; let x := e p; let uf : Model n → ℝ := fun y => u (e.symm y)
  have hx : x ∈ e.target := e.map_source (mem_chart_source _ p)
  have huf_sm : ContDiffAt ℝ ↑(⊤ : ℕ∞) uf x := contMDiffAt_iff_contDiffAt.mp (hu.contMDiffAt.comp x
      ((contMDiffOn_chart_symm (I := In n)
        (n := ↑(⊤ : ℕ∞)) (x := p)).contMDiffAt (e.open_target.mem_nhds hx)))
  have hloc_max : IsLocalMax uf x := by
    filter_upwards [e.open_target.mem_nhds hx] with y _
    simpa only [uf, x, e.left_inv (mem_chart_source _ p)] using hmax (e.symm y)
  have hfd0 : fderiv ℝ uf x = 0 := hloc_max.fderiv_eq_zero
  have hcd0 : ∀ a : Fin n, cderiv a uf x = 0 := fun a => by
    unfold cderiv coordinateDerivative; rw [hfd0]; simp
  let H : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    cderiv i (cderiv j uf) x
  have hH_nsd : ∀ v : Fin n → ℝ, ∑ i, ∑ j, v i * H i j * v j ≤ 0 := by
    intro v; let vm : Model n := WithLp.toLp 2 v; let φ : ℝ → ℝ := fun τ => uf (x + τ • vm)
    have hφ_max : IsLocalMax φ 0 := by
      have hc : ContinuousAt (fun τ : ℝ => x + τ • vm) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have h0 : x + (0 : ℝ) • vm = x := by simp
      have hmax' : ∀ᶠ y in nhds (x + (0 : ℝ) • vm), uf y ≤ uf x := h0.symm ▸ hloc_max
      filter_upwards [hc.eventually hmax'] with τ hτ; have hτ' : uf (x + τ • vm) ≤ uf x := hτ
      simpa only [φ, zero_smul, add_zero] using hτ'
    have hfd_ev : ∀ᶠ τ in nhds (0 : ℝ),
        HasDerivAt φ (fderiv ℝ uf (x + τ • vm) vm) τ := by
      have hc : ContinuousAt (fun τ : ℝ => x + τ • vm) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have h0 : x + (0 : ℝ) • vm = x := by simp
      have hsm' : ∀ᶠ y in nhds (x + (0 : ℝ) • vm), ContDiffAt ℝ 3 uf y := h0.symm ▸ ev_c3 huf_sm
      filter_upwards [hc.eventually hsm'] with τ hτ
      have hda : HasDerivAt (fun s : ℝ => x + s • vm) vm τ := by
        simpa using ((hasDerivAt_id τ).smul_const vm).const_add x
      exact (hτ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt τ hda
    have hderiv_eq : deriv φ =ᶠ[nhds (0 : ℝ)] fun τ => fderiv ℝ uf (x + τ • vm) vm :=
      hfd_ev.mono fun τ hτ => hτ.deriv
    have hd2 : HasDerivAt (deriv φ) (fderiv ℝ (fderiv ℝ uf) x vm vm) 0 := by
      let ev : (Model n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ vm
      have hfd_d : DifferentiableAt ℝ (fderiv ℝ uf) x :=
        (huf_sm.fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero
      have hda : HasDerivAt (fun s : ℝ => x + s • vm) vm 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vm).const_add x
      have h0 : x + (0 : ℝ) • vm = x := by simp
      have hev_f : HasFDerivAt (fun z => fderiv ℝ uf z vm)
          (ev.comp (fderiv ℝ (fderiv ℝ uf) x)) (x + (0 : ℝ) • vm) :=
        h0.symm ▸ (ev.hasFDerivAt.comp x hfd_d.hasFDerivAt)
      have hc := hev_f.comp_hasDerivAt 0 hda
      exact hc.congr_of_eventuallyEq (hderiv_eq.mono fun _ hτ => hτ)
    have hd2_nonpos : fderiv ℝ (fderiv ℝ uf) x vm vm ≤ 0 := by
      by_contra hpos
      have hpos' : 0 < fderiv ℝ (fderiv ℝ uf) x vm vm := lt_of_not_ge hpos
      have hd0 : deriv φ 0 = 0 := by rw [hderiv_eq.self_of_nhds]; simp [hfd0]
      have hdiff_ev : ∀ᶠ τ in nhds (0 : ℝ), DifferentiableAt ℝ φ τ :=
        hfd_ev.mono fun τ hτ => hτ.differentiableAt
      have hslope : Tendsto (fun τ : ℝ => τ⁻¹ * deriv φ τ)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (fderiv ℝ (fderiv ℝ uf) x vm vm)) := by
        simpa [hd0, smul_eq_mul] using hd2.tendsto_slope_zero_right
      have hdp_pos : ∀ᶠ τ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < deriv φ τ := by
        filter_upwards [(tendsto_order.1 hslope).1 0 hpos', self_mem_nhdsWithin] with τ hτ hτp
        have h1 : 0 < τ * (τ⁻¹ * deriv φ τ) := mul_pos hτp hτ
        rwa [← mul_assoc, mul_inv_cancel₀ hτp.ne', one_mul] at h1
      rcases Metric.mem_nhdsWithin_iff.mp
          (Filter.inter_mem hdp_pos (nhdsWithin_le_nhds (Filter.inter_mem hφ_max hdiff_ev))) with
        ⟨δ, hδ, hsub⟩
      have hmem_Ioo : ∀ τ ∈ Set.Ioo (0 : ℝ) δ,
          0 < deriv φ τ ∧ φ τ ≤ φ 0 ∧ DifferentiableAt ℝ φ τ := fun τ hτ => by
        have hm : τ ∈ ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
          ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ.1]; exact hτ.2, hτ.1⟩
        exact ⟨(hsub hm).1, (hsub hm).2.1, (hsub hm).2.2⟩
      have hcont_Icc : ContinuousOn φ (Set.Icc 0 (δ / 2)) := by
        intro τ hτ
        rcases eq_or_lt_of_le hτ.1 with rfl | hτp
        · exact hfd_ev.self_of_nhds.continuousAt.continuousWithinAt
        · exact (hmem_Ioo τ ⟨hτp, by linarith [hτ.2]⟩).2.2.continuousAt.continuousWithinAt
      have hdiff_Ioo : DifferentiableOn ℝ φ (Set.Ioo 0 (δ / 2)) := fun τ hτ =>
        (hmem_Ioo τ ⟨hτ.1, by linarith [hτ.2]⟩).2.2.differentiableWithinAt
      rcases exists_deriv_eq_slope φ (half_pos hδ) hcont_Icc hdiff_Ioo with ⟨ξ, hξ, hξ_eq⟩
      have hξ_pos : 0 < deriv φ ξ := (hmem_Ioo ξ ⟨hξ.1, by linarith [hξ.2]⟩).1
      have hφ_le : φ (δ / 2) ≤ φ 0 := (hmem_Ioo (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩).2.1
      rw [hξ_eq, sub_zero, div_pos_iff_of_pos_right (half_pos hδ)] at hξ_pos; linarith
    have hexpand : fderiv ℝ (fderiv ℝ uf) x vm vm = ∑ i, ∑ j, v i * H i j * v j := by
      have hHij : ∀ i j : Fin n, H i j =
          fderiv ℝ (fderiv ℝ uf) x (esg i 1) (esg j 1) := by
        intro i j; let evj : (Model n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (esg j 1)
        have hfd_d : DifferentiableAt ℝ (fderiv ℝ uf) x :=
          (huf_sm.fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero
        have hc : HasFDerivAt (cderiv j uf) (evj.comp (fderiv ℝ (fderiv ℝ uf) x)) x :=
          evj.hasFDerivAt.comp x hfd_d.hasFDerivAt
        rw [show H i j = cderiv i (cderiv j uf) x from rfl, cd_fd i hc]; rfl
      have hsum1 : fderiv ℝ (fderiv ℝ uf) x vm =
          ∑ i : Fin n, v i • fderiv ℝ (fderiv ℝ uf) x (esg i 1) := by
        refine (congrArg (fderiv ℝ (fderiv ℝ uf) x) (piLp_eq_sum_single vm)).trans ?_
        rw [map_sum]; exact sum_congr rfl fun i _ => map_smul _ _ _
      rw [hsum1, _root_.sum_apply]; refine sum_congr rfl fun i _ => ?_
      rw [smul_apply, smul_eq_mul]
      have hsum2 : fderiv ℝ (fderiv ℝ uf) x (esg i 1) vm =
          ∑ j : Fin n, v j * H i j := by
        conv_lhs => rw [piLp_eq_sum_single vm]
        rw [map_sum]; refine sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul, hHij]
      rw [hsum2, mul_sum]; exact sum_congr rfl fun j _ => by ring
    rwa [← hexpand]
  let G : Matrix (Fin n) (Fin n) ℝ := chartMetric g p x
  let D : Model n →L[ℝ] TangentSpace (In n) (e.symm x) := mfderiv (In n) (In n) e.symm x
  have hD_vec : ∀ w : Fin n → ℝ, (∑ i, ∑ j, w i * G i j * w j) =
        g.inner (e.symm x) (∑ k, w k • D (esg k 1))
          (∑ k, w k • D (esg k 1)) := fun w => by
    simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
      have hsym : g.inner (e.symm x) (D (esg a 1)) (D (esg b 1)) = g.inner (e.symm x) (D (esg b 1))
            (D (esg a 1)) := g.toRiemannianMetric.symm _ _ _
      change w a * g.inner (e.symm x) (D (esg a 1)) (D (esg b 1)) * w b = _; rw [hsym]; ring
  have hG_sym : G.transpose = G := by ext i j; exact g.toRiemannianMetric.symm _ _ _
  have hG_inj : ∀ w : Fin n → ℝ, G.mulVec w = 0 → w = 0 := by
    intro w hw
    have hq0 : (∑ i, ∑ j, w i * G i j * w j) = 0 := by
      have : (∑ i, ∑ j, w i * G i j * w j) = ∑ i, w i * (G.mulVec w) i :=
        sum_congr rfl fun i _ => by
          simp only [Matrix.mulVec, dotProduct, mul_sum]; exact sum_congr rfl fun j _ => by ring
      rw [this, hw]; simp
    have hsum_in : g.inner (e.symm x) (D (WithLp.toLp 2 w)) (D (WithLp.toLp 2 w)) = 0 := by
      have hDsum : D (WithLp.toLp 2 w) = ∑ k : Fin n, w k • D (esg k 1) := by
        refine (congrArg D (piLp_eq_sum_single (WithLp.toLp 2 w))).trans ?_
        rw [map_sum]; exact sum_congr rfl fun k _ => map_smul D (w k) _
      rw [hDsum, ← hD_vec w, hq0]
    have hDw0 : D (WithLp.toLp 2 w) = 0 := by
      by_contra hne
      exact (g.toRiemannianMetric.pos _ _ hne).ne' hsum_in
    have hD_left : (mfderiv (In n) (In n)
        e (e.symm x)).comp D = ContinuousLinearMap.id ℝ (Model n) := by
      have hd1 := ((contMDiffOn_chart (I := In n) (n := ↑(⊤ : ℕ∞)) (x := p)).contMDiffAt
        (e.open_source.mem_nhds (e.map_target hx))).mdifferentiableAt (by simp)
      have hd2 := ((contMDiffOn_chart_symm (I := In n) (n := ↑(⊤ : ℕ∞)) (x := p)).contMDiffAt
        (e.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
      have hev : (e ∘ e.symm : Model n → Model n) =ᶠ[nhds x] id :=
        Filter.eventually_of_mem (e.open_target.mem_nhds hx) fun y hy => e.right_inv hy
      exact (mfderiv_comp x hd1 hd2).symm.trans (hev.mfderiv_eq.trans mfderiv_id)
    have hwm0 : (WithLp.toLp 2 w : Model n) = 0 := by
      have h0' : mfderiv (In n)
          (In n) e (e.symm x) (D (WithLp.toLp 2 w)) = 0 := by
        rw [hDw0, map_zero]
      have happ : mfderiv (In n) (In n) e (e.symm x) (D (WithLp.toLp 2 w)) =
          WithLp.toLp 2 w := congrArg (fun M => M (WithLp.toLp 2 w)) hD_left
      exact happ.symm.trans h0'
    ext k; exact congrArg (fun z : Model n => z k) hwm0
  have hG_unit : IsUnit G.det := by
    rw [isUnit_iff_ne_zero]; intro hdet
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨w, hw_ne, hw0⟩
    exact hw_ne (hG_inj w hw0)
  have hGGinv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hG_unit
  have hGinv_sym : ∀ i j, (G⁻¹) i j = (G⁻¹) j i := fun i j => by
    have ht : (G⁻¹).transpose = G⁻¹ := by rw [Matrix.transpose_nonsing_inv, hG_sym]
    exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j i) ht
  have hGinv_psd : ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, v i * (G⁻¹) i j * v j := fun v => by
    by_cases hn : n = 0
    · subst hn; simp
    · let w : Fin n → ℝ := G⁻¹.mulVec v
      have hGw : G.mulVec w = v := by simp only [w, Matrix.mulVec_mulVec, hGGinv, Matrix.one_mulVec]
      have heq : (∑ i, ∑ j, v i * (G⁻¹) i j * v j) = ∑ i, ∑ j, w i * G i j * w j := by
        calc (∑ i, ∑ j, v i * (G⁻¹) i j * v j)
            = ∑ i, v i * w i := sum_congr rfl fun i _ => by
                simp only [w, Matrix.mulVec, dotProduct, mul_sum]
                exact sum_congr rfl fun j _ => by ring
          _ = ∑ i, (G.mulVec w) i * w i := by rw [hGw]
          _ = ∑ j, ∑ i, w i * G i j * w j := sum_congr rfl fun j _ => by
                simp only [Matrix.mulVec, dotProduct, sum_mul]
                exact sum_congr rfl fun i _ => by
                  have hs : G j i = G i j :=
                    congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hG_sym
                  rw [hs]; ring
          _ = ∑ i, ∑ j, w i * G i j * w j := sum_comm
      rw [heq, hD_vec w]; set vec := ∑ k : Fin n, w k • D (esg k 1)
      by_cases hvz : vec = 0
      · rw [hvz, map_zero]
      · exact (g.toRiemannianMetric.pos _ _ hvz).le
  unfold laplacian
  have hsimp : (∑ i, ∑ j, ((G)⁻¹) i j *
      (H i j - ∑ a, christoffel (chartMetric g p) x a i j * cderiv a uf x)) =
      ∑ i, ∑ j, (G⁻¹) i j * H i j := by
    simp only [hcd0, mul_zero, sum_const_zero, sub_zero]
  exact hsimp.trans_le (tr_le G⁻¹ H hGinv_sym hGinv_psd hH_nsd)
private lemma lp_mn {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model n) M]
    [IsManifold (In n) ↑(⊤ : ℕ∞) M]
    (g : SmoothMetric n M) {u : M → ℝ}
    (hu : ContMDiff (In n) I1 ↑(⊤ : ℕ∞) u)
    {p : M} (hmin : ∀ q : M, u p ≤ u q) :
    0 ≤ laplacian g p u := by
  have hneg_sm : ContMDiff (In n) I1 ↑(⊤ : ℕ∞) (fun q => -u q) := contDiff_neg.contMDiff.comp hu
  have h := lp_mx g hneg_sm (p := p) (fun q => neg_le_neg (hmin q))
  have hlin : laplacian g p (fun q => -u q) = -laplacian g p u := by
    have hcd_n : ∀ (k : Fin n) (f : Model n → ℝ) (y : Model n),
        cderiv k (fun z => -f z) y = -cderiv k f y := fun k f y => by
      unfold cderiv coordinateDerivative; change fderiv ℝ (-f) y (esg k 1) = _; rw [fderiv_neg]; rfl
    have h2 : ∀ i j : Fin n, cderiv i (cderiv j (fun y => -u ((chartAt (Model n) p).symm y)))
        (chartAt (Model n) p p) =
        -cderiv i (cderiv j (fun y => u ((chartAt (Model n) p).symm y)))
          (chartAt (Model n) p p) := fun i j => by
      have hf : cderiv j (fun y => -u ((chartAt (Model n) p).symm y)) =
          fun z => -cderiv j (fun y => u ((chartAt (Model n) p).symm y)) z :=
        funext fun z => hcd_n j _ z
      rw [hf, hcd_n]
    unfold laplacian
    dsimp only
    simp only [h2, hcd_n, mul_neg]; rw [← Finset.sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]; refine sum_congr rfl fun j _ => ?_
    rw [Finset.sum_neg_distrib]; ring
  linarith

/-- **Theorem 1.3 (Sharp nonpositive-curvature obstruction).**
On any compact nonempty smooth `n`-manifold `(M, g)`, for any constants `κ > 0`, `q > 1`,
`R₀ ≤ 0`, and `c ∈ ℝ`, and any smooth positive solution `u : M → ℝ` of the Yamabe-type equation
`-κ Δ_g u + R₀ u = c u^q`:
1. If `R₀ < 0`, then `c < 0` and `u` is constant on `M` (and `u ≡ 1` whenever `c = R₀`, ruling out
   all non-trivial unit-volume constant-scalar-curvature conformal deformations when `R₀ < 0`);
2. If `R₀ = 0`, then `c = 0` and `Δ_g u ≡ 0` on `M` (and in the `1`-periodic one-dimensional
   reduction `-κ u''(θ) = c u(θ)^q`, `c = 0` and `u` is constant).
Consequently, strict positivity `R₀ > 0` of the constant scalar curvature is necessary for the
Schoen-Delaunay conformal deformation mechanism on `M_m = Sol_{A_m} × S^3`. -/
theorem mathoverflow_190581_nonpos_obstruction :
    (∀ {n : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M] [Nonempty M]
      [ChartedSpace (Model n) M]
      [IsManifold (modelWithCornersSelf ℝ (Model n)) ((⊤ : ℕ∞) : WithTop ℕ∞) M]
      (g : SmoothMetric n M) {κ q R₀ c : ℝ} {u : M → ℝ},
      0 < κ → 1 < q →
      ContMDiff (modelWithCornersSelf ℝ (Model n)) (modelWithCornersSelf ℝ ℝ)
        ((⊤ : ℕ∞) : WithTop ℕ∞) u →
      (∀ p : M, 0 < u p) →
      (∀ p : M, -κ * laplacian g p u + R₀ * u p = c * Real.rpow (u p) q) →
      (R₀ < 0 → c < 0 ∧ (∀ p₁ p₂ : M, u p₁ = u p₂) ∧ (c = R₀ → ∀ p : M, u p = 1)) ∧
      (R₀ = 0 → c = 0 ∧ ∀ p : M, laplacian g p u = 0)) ∧
    (∀ {κ q c : ℝ} {u : ℝ → ℝ},
      0 < κ → ContDiff ℝ 2 u → (∀ θ : ℝ, u (θ + 1) = u θ) → (∀ θ : ℝ, 0 < u θ) →
      (∀ θ : ℝ, -κ * deriv (deriv u) θ = c * Real.rpow (u θ) q) →
      c = 0 ∧ ∀ θ₁ θ₂ : ℝ, u θ₁ = u θ₂) := by
  refine ⟨?_, ?_⟩
  · intro n M _ _ hne _ _ g κ q R₀ c u hκ hq hu hupos hpde
    rcases isCompact_univ.exists_isMaxOn Set.univ_nonempty hu.continuous.continuousOn with
      ⟨pmax, _, hmax⟩
    rcases isCompact_univ.exists_isMinOn Set.univ_nonempty hu.continuous.continuousOn with
      ⟨pmin, _, hmin⟩
    have hl_max : laplacian g pmax u ≤ 0 := lp_mx g hu fun p => hmax (Set.mem_univ p)
    have hl_min : 0 ≤ laplacian g pmin u := lp_mn g hu fun p => hmin (Set.mem_univ p)
    have hpow_split : ∀ p : M, Real.rpow (u p) q = u p * Real.rpow (u p) (q - 1) := fun p => by
      change (u p) ^ q = u p * (u p) ^ (q - 1); have h1 := Real.rpow_add (hupos p) 1 (q - 1)
      rw [Real.rpow_one, show 1 + (q - 1) = q by ring] at h1; exact h1
    have hmax_ineq : R₀ ≤ c * Real.rpow (u pmax) (q - 1) := by
      have he := hpde pmax; rw [hpow_split pmax] at he
      have h1 : R₀ * u pmax ≤ c * Real.rpow (u pmax) (q - 1) * u pmax := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hκ.le hl_max]
      exact le_of_mul_le_mul_right h1 (hupos pmax)
    have hmin_ineq : c * Real.rpow (u pmin) (q - 1) ≤ R₀ := by
      have he := hpde pmin; rw [hpow_split pmin] at he
      have h1 : c * Real.rpow (u pmin) (q - 1) * u pmin ≤ R₀ * u pmin := by
        nlinarith [mul_nonneg hκ.le hl_min]
      exact le_of_mul_le_mul_right h1 (hupos pmin)
    have hr_min_pos : 0 < Real.rpow (u pmin) (q - 1) := Real.rpow_pos_of_pos (hupos pmin) _
    have hr_max_pos : 0 < Real.rpow (u pmax) (q - 1) := Real.rpow_pos_of_pos (hupos pmax) _
    refine ⟨fun hR_neg => ?_, fun hR_zero => ?_⟩
    · have hc_neg : c < 0 := by
        by_contra hc_nn
        have : 0 ≤ c * Real.rpow (u pmin) (q - 1) := mul_nonneg (le_of_not_gt hc_nn) hr_min_pos.le
        linarith
      have hr_le : Real.rpow (u pmax) (q - 1) ≤ Real.rpow (u pmin) (q - 1) :=
        le_of_mul_le_mul_left (by linarith [hmin_ineq, hmax_ineq] :
          (-c) * Real.rpow (u pmax) (q - 1) ≤ (-c) * Real.rpow (u pmin) (q - 1))
          (neg_pos.mpr hc_neg)
      have hum_eq : u pmax = u pmin := by
        have hle : u pmin ≤ u pmax := hmin (Set.mem_univ pmax)
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact heq.symm
        · exfalso
          exact not_lt_of_ge hr_le (Real.rpow_lt_rpow (hupos pmin).le hlt (sub_pos.mpr hq))
      have hconst : ∀ p : M, u p = u pmin := fun p =>
        le_antisymm ((hmax (Set.mem_univ p)).trans_eq hum_eq) (hmin (Set.mem_univ p))
      refine ⟨hc_neg, fun p₁ p₂ => (hconst p₁).trans (hconst p₂).symm, fun hcR p => ?_⟩
      rw [hconst p]; rw [hcR] at hmax_ineq hmin_ineq; rw [hum_eq] at hmax_ineq
      have hr1 : (u pmin) ^ (q - 1) = (1 : ℝ) := by
        change Real.rpow (u pmin) (q - 1) = 1; nlinarith [hmax_ineq, hmin_ineq, hR_neg]
      by_contra hne1
      rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
      · have hlt' := Real.rpow_lt_rpow (hupos pmin).le hlt1 (sub_pos.mpr hq)
        rw [Real.one_rpow] at hlt'; linarith
      · have hgt' := Real.rpow_lt_rpow zero_le_one hgt1 (sub_pos.mpr hq)
        rw [Real.one_rpow] at hgt'; linarith
    · rw [hR_zero] at hmax_ineq hmin_ineq
      have hc0 : c = 0 := by
        by_contra hne0
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · linarith [mul_neg_of_neg_of_pos hlt hr_max_pos]
        · linarith [mul_pos hgt hr_min_pos]
      refine ⟨hc0, fun p => ?_⟩
      have he := hpde p; rw [hR_zero, hc0, zero_mul, add_zero, zero_mul] at he
      have : laplacian g p u = 0 := by nlinarith [hκ]
      exact this
  · intro κ q c u hκ hu hper hupos hode
    have hdu : ContDiff ℝ 1 (deriv u) :=
      ((contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp hu).2.2
    have hdu_per : ∀ θ : ℝ, deriv u (θ + 1) = deriv u θ := fun θ => by
      have hc : HasDerivAt (fun s => u (s + 1)) (deriv u (θ + 1) * 1) θ :=
        ((hu.differentiable (by norm_num) (θ + 1)).hasDerivAt).comp θ
          ((hasDerivAt_id θ).add_const 1)
      rw [mul_one, show (fun s => u (s + 1)) = u from funext hper] at hc; exact hc.deriv.symm
    rcases isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), le_rfl, zero_le_one⟩
      hu.continuous.continuousOn with ⟨θmax, _, hmax0⟩
    rcases isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), le_rfl, zero_le_one⟩
      hu.continuous.continuousOn with ⟨θmin, _, hmin0⟩
    have hzper : ∀ (θ : ℝ) (k : ℤ), u (θ + (k : ℝ)) = u θ := fun θ k => by
      induction k using Int.induction_on with
      | zero => simp
      | succ n ih =>
        push_cast; rw [show θ + ((n : ℝ) + 1) = (θ + (n : ℝ)) + 1 by ring, hper]; simpa using ih
      | pred n ih =>
        push_cast; rw [← hper (θ + (-(n : ℝ) - 1)),
          show θ + (-(n : ℝ) - 1) + 1 = θ + (-(n : ℝ)) by ring]; simpa using ih
    have hglob : ∀ θ : ℝ, u θmin ≤ u θ ∧ u θ ≤ u θmax := fun θ => by
      let r : ℝ := θ + (-(Int.floor θ) : ℤ)
      have hr : r ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by simp [r]; linarith [Int.floor_le θ], by simp [r]; linarith [Int.lt_floor_add_one θ]⟩
      have heq : u r = u θ := hzper θ (-Int.floor θ); exact ⟨heq ▸ hmin0 hr, heq ▸ hmax0 hr⟩
    have hdd_sign : ∀ (f : ℝ → ℝ), ContDiff ℝ 2 f → ∀ θ₀ : ℝ, (∀ θ, f θ ≤ f θ₀) →
        deriv (deriv f) θ₀ ≤ 0 := by
      intro f hf θ₀ hfm
      have hdf : ContDiff ℝ 1 (deriv f) :=
        ((contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp hf).2.2
      have hd0 : deriv f θ₀ = 0 := IsLocalMax.deriv_eq_zero (Eventually.of_forall hfm)
      by_contra hpos
      have hpos' : 0 < deriv (deriv f) θ₀ := lt_of_not_ge hpos
      have hda := (hdf.differentiable one_ne_zero θ₀).hasDerivAt
      have hslope : Tendsto (fun t : ℝ => t⁻¹ * deriv f (θ₀ + t))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv (deriv f) θ₀)) := by
        simpa [hd0, smul_eq_mul] using hda.tendsto_slope_zero_right
      have hdp : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < deriv f (θ₀ + t) := by
        filter_upwards [(tendsto_order.1 hslope).1 0 hpos', self_mem_nhdsWithin] with t ht htp
        have h1 : 0 < t * (t⁻¹ * deriv f (θ₀ + t)) := mul_pos htp ht
        rwa [← mul_assoc, mul_inv_cancel₀ htp.ne', one_mul] at h1
      rcases Metric.mem_nhdsWithin_iff.mp hdp with ⟨δ, hδ, hsub⟩
      rcases exists_deriv_eq_slope f (show θ₀ < θ₀ + δ / 2 by linarith)
        hf.continuous.continuousOn (hf.differentiable (by norm_num)).differentiableOn with
        ⟨ξ, hξ, hξ_eq⟩
      have hξ_m : ξ - θ₀ ∈ ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
        ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hξ.1)]
            linarith [hξ.2], sub_pos.mpr hξ.1⟩
      have hξ_p : 0 < deriv f ξ := by
        have h0' : 0 < deriv f (θ₀ + (ξ - θ₀)) := hsub hξ_m
        rwa [add_sub_cancel] at h0'
      rw [hξ_eq, add_sub_cancel_left, div_pos_iff_of_pos_right (half_pos hδ)] at hξ_p
      linarith [hfm (θ₀ + δ / 2)]
    have hdd_max : deriv (deriv u) θmax ≤ 0 := hdd_sign u hu θmax fun θ => (hglob θ).2
    have hdd_min : 0 ≤ deriv (deriv u) θmin := by
      have h := hdd_sign (fun θ => -u θ) hu.neg θmin fun θ => neg_le_neg (hglob θ).1
      have hn : deriv (deriv (fun θ => -u θ)) θmin = -deriv (deriv u) θmin := by
        have h1 : deriv (fun θ => -u θ) = fun θ => -deriv u θ := funext fun θ => deriv.neg
        rw [h1]; exact deriv.neg
      linarith
    have hc0 : c = 0 := by
      have e1 := hode θmax; have e2 := hode θmin
      have p1 : 0 < Real.rpow (u θmax) q := Real.rpow_pos_of_pos (hupos θmax) q
      have p2 : 0 < Real.rpow (u θmin) q := Real.rpow_pos_of_pos (hupos θmin) q
      have h1 : 0 ≤ c * Real.rpow (u θmax) q := by
        linarith [mul_nonpos_of_nonneg_of_nonpos hκ.le hdd_max]
      have h2 : c * Real.rpow (u θmin) q ≤ 0 := by linarith [mul_nonneg hκ.le hdd_min]
      by_contra hne0
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · linarith [mul_neg_of_neg_of_pos hlt p1]
      · linarith [mul_pos hgt p2]
    have hdd_zero : ∀ θ : ℝ, deriv (deriv u) θ = 0 := fun θ => by
      have e := hode θ; rw [hc0, zero_mul] at e; nlinarith [hκ]
    have hdu_const : ∀ θ : ℝ, deriv u θ = deriv u 0 := fun θ =>
      is_const_of_deriv_eq_zero (hdu.differentiable one_ne_zero) hdd_zero θ 0
    have hdu_zero : ∀ θ : ℝ, deriv u θ = 0 := by
      have h0 : deriv u 0 = 0 := by
        have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun θ _ => (hu.differentiable (by norm_num) θ).hasDerivAt)
          (hdu.continuous.intervalIntegrable 0 1)
        simp only [hdu_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
          show u 1 = u 0 from by simpa using hper 0, sub_self] at hi
        exact hi
      intro θ; rw [hdu_const θ, h0]
    exact ⟨hc0, fun θ₁ θ₂ =>
      is_const_of_deriv_eq_zero (hu.differentiable (by norm_num)) hdu_zero θ₁ θ₂⟩

/-- **Theorem 1.2 (Countably infinite topologically distinct family of compact connected smooth
`6`-manifolds `M_m = Sol_{A_m} × S^3`).**
For every integer `m ≥ 1`, there exists a compact, connected, second-countable, Hausdorff and
regular smooth `6`-manifold `M_m` together with a `C^∞`-continuous one-parameter family
`g_m : [0, 1] → SmoothMetric 6 M_m` of smooth Riemannian metrics satisfying all five conditions of
`requestedFamily` (continuity in the `C^∞` topology, identical constant strictly positive scalar
curvature `R_{0,m} = max(25 π^2, 5 (2 log((m + √(m^2 + 4))/2))^2) > 0`, fixed conformal class,
constant strictly positive finite `6`-dimensional Riemannian volume, and pairwise non-isometry). -/
theorem mathoverflow_190581_infinite_family (m : ℕ) (hm : 1 ≤ m) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : T3Space M)
      (_ : SecondCountableTopology M) (_ : CompactSpace M) (_ : ConnectedSpace M)
      (_ : ChartedSpace (Model 6) M)
      (_ : IsManifold (modelWithCornersSelf ℝ (Model 6)) ((⊤ : ℕ∞) : WithTop ℕ∞) M)
      (g : Time → SmoothMetric 6 M),
      requestedFamily g ∧
      (let c := max (25 * Real.pi ^ 2)
        (5 * (2 * Real.log (((m : ℝ) + Real.sqrt ((m : ℝ) ^ 2 + 4)) / 2)) ^ 2)
       0 < c ∧ ∀ (t : Time) (p : M), scalar (chartMetric (g t) p) (chartAt (Model 6) p p) = c) ∧
      (∀ t : Time, 0 < metricVolume (g t) ∧ metricVolume (g t) < ⊤) := by
  refine ⟨Mf m, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, gFm m, ?_, ?_,
    vol_pos m⟩
  · exact ⟨smoothTopologyPath_famMetric m,
      ⟨rZr m, sc_gF m⟩,
      cf_gF m,
      vol_cst m,
      fun s t hst => n_iso hm hst⟩
  · exact ⟨rZ_p m, sc_gF m⟩

/-- **Theorem 1.1 (Affirmative resolution of MathOverflow 190581 on a compact connected smooth
`6`-manifold with explicit constant scalar curvature `25 π^2`).**
Setting `m = 1` (Arnold's cat matrix `A_1 = [[2, 1], [1, 1]]`) gives a compact, connected,
second-countable, Hausdorff and regular smooth `6`-manifold `M = Sol_{A_1} × S^3` carrying a
smooth family `g : [0, 1] → SmoothMetric 6 M` in a single conformal class with constant positive
scalar curvature `25 π^2`, identical strictly positive finite volume, and pairwise non-isometric
metrics. -/
theorem mathoverflow_190581_connected :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : T3Space M)
      (_ : SecondCountableTopology M) (_ : CompactSpace M) (_ : ConnectedSpace M)
      (_ : ChartedSpace (Model 6) M)
      (_ : IsManifold (modelWithCornersSelf ℝ (Model 6)) ((⊤ : ℕ∞) : WithTop ℕ∞) M)
      (g : Time → SmoothMetric 6 M),
      requestedFamily g ∧
      (∀ (t : Time) (p : M),
        scalar (chartMetric (g t) p) (chartAt (Model 6) p p) = 25 * Real.pi ^ 2) ∧
      (∀ t : Time, 0 < metricVolume (g t) ∧ metricVolume (g t) < ⊤) := by
  refine ⟨Mf 1, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, gFm 1,
    ⟨smoothTopologyPath_famMetric 1, ⟨rZr 1, sc_gF 1⟩, cf_gF 1, vol_cst 1,
      fun s t hst => n_iso le_rfl hst⟩,
    fun t p => (sc_gF 1 t p).trans rZero_one,
    vol_pos 1⟩

end Mathoverflow190581

end
