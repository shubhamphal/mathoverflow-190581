module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff

@[expose] public section

set_option maxSynthPendingDepth 3

namespace Mathoverflow190581

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev SmoothMetric (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (modelWithCornersSelf ℝ (Model n)) ((⊤ : ℕ∞) : WithTop ℕ∞) M] :=
  Bundle.ContMDiffRiemannianMetric (modelWithCornersSelf ℝ (Model n)) ((⊤ : ℕ∞) : WithTop ℕ∞)
    (Model n) (TangentSpace (modelWithCornersSelf ℝ (Model n)) (M := M))

noncomputable def chartMetric {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (modelWithCornersSelf ℝ (Model n)) ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    (g : SmoothMetric n M) (p : M) (x : Model n) : Matrix (Fin n) (Fin n) ℝ :=
  let inv := (chartAt (Model n) p).symm
  let D := mfderiv (modelWithCornersSelf ℝ (Model n)) (modelWithCornersSelf ℝ (Model n)) inv x
  fun i j => g.inner (inv x) (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))

noncomputable def coordinateDerivative {n : ℕ} (i : Fin n) (f : Model n → ℝ) (x : Model n) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

noncomputable def christoffel {n : ℕ} (g : Model n → Matrix (Fin n) (Fin n) ℝ)
    (x : Model n) (a i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ b, ((g x)⁻¹) a b *
    (coordinateDerivative i (fun y => g y j b) x +
      coordinateDerivative j (fun y => g y i b) x -
      coordinateDerivative b (fun y => g y i j) x)

noncomputable def curvature {n : ℕ} (g : Model n → Matrix (Fin n) (Fin n) ℝ)
    (x : Model n) (a i j k : Fin n) : ℝ :=
  coordinateDerivative i (fun y => christoffel g y a j k) x -
    coordinateDerivative j (fun y => christoffel g y a i k) x +
    ∑ b, (christoffel g x a i b * christoffel g x b j k -
      christoffel g x a j b * christoffel g x b i k)

abbrev ChartMetric (n : ℕ) := Model n → Matrix (Fin n) (Fin n) ℝ

noncomputable def ricci {n : ℕ} (g : ChartMetric n) (x : Model n) (j k : Fin n) : ℝ :=
  ∑ a, curvature g x a a j k

noncomputable def scalar {n : ℕ} (g : ChartMetric n) (x : Model n) : ℝ :=
  ∑ i, ∑ j, ((g x)⁻¹) i j * ricci g x i j

noncomputable def laplacian {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (modelWithCornersSelf ℝ (Model n)) ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    (g : SmoothMetric n M) (p : M) (u : M → ℝ) : ℝ :=
  let cm := chartMetric g p
  let x := chartAt (Model n) p p
  let uf := fun y => u ((chartAt (Model n) p).symm y)
  ∑ i, ∑ j, ((cm x)⁻¹) i j *
    (coordinateDerivative i (coordinateDerivative j uf) x -
      ∑ a, christoffel cm x a i j * coordinateDerivative a uf x)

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

abbrev Time := Set.Icc (0 : ℝ) 1

def smoothTopologyPath {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (modelWithCornersSelf ℝ (Model n)) ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    (g : Time → SmoothMetric n M) : Prop :=
  ∀ (p : M) (i j : Fin n) (k : ℕ),
    ContinuousOn (fun z : Time × Model n =>
      iteratedFDeriv ℝ k (fun x => chartMetric (g z.1) p x i j) z.2)
      (Set.univ ×ˢ (chartAt (Model n) p).target)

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

def solMatrix (m : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j =>
    if i = 0 then (if j = 0 then (m : ℤ) ^ 2 + 1 else (m : ℤ))
    else (if j = 0 then (m : ℤ) else 1)

theorem mathoverflow_190581_monodromy_invariants (m : ℕ) (hm : 1 ≤ m) :
    (solMatrix m).det = 1 ∧
    (solMatrix m).trace = (m : ℤ) ^ 2 + 2 ∧
    Nonempty (((Fin 2 → ℤ) ⧸ LinearMap.range (Matrix.mulVecLin (solMatrix m - 1))) ≃+
      ZMod m × ZMod m) ∧
    Nat.card ((Fin 2 → ℤ) ⧸ LinearMap.range (Matrix.mulVecLin (solMatrix m - 1))) = m ^ 2 := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end Mathoverflow190581

end
