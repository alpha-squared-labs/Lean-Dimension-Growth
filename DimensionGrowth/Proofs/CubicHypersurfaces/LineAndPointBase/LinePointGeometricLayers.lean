/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointGeometricMask
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointNonoppositeFourier
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTwistFamily
import all DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.GeometricTwistSupport
import all DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.GeometricTwistParameters

/-! Original-character stalks on the two-nonzero-endpoint part of the count with a base line and
isolated points when neither the quadrics nor the normal coordinates descend. The original open
set is fixed while the geometric quadratic and frame parameters freeze. -/
@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth.LinePoint
open QuaternaryFiniteTwists (Parameters)
variable {k : Type} [Field k] {n f : ℕ}

def retainedPhase (M : NormalForms (Alg k) 4 f) (E : Endpoint k n f 4)
    (z : Vec (Alg k) (4+f)) (w : Vec (Alg k) (f+4)) : Phase k 0 6 where
  domain _ := retained E.normalOpen (front z) (twoEndpointFiber M (front z) (back z))
  value _ x := eval (Fin.append z x) (twoEndpointResidualPolynomial M) + dot w (pairCoefficients M (front (n:=f) z) x)

def geometricDegreeSupport [Fintype k] (H : EtaleData) (M : NormalForms (Alg k) 4 f) (E : Endpoint k n f 4)
    (ψ : AddChar k ℂ) (e i : ℕ) : Set (Vec (Alg k) ((4+f)+(f+4))) :=
  joint fun z ↦ {w | affineDim (retained E.normalOpen (front z) (twoEndpointFiber M (front z) (back z)))=e ∧
    H.rank (retainedPhase M E z w) ψ 0 i≠0}

private theorem frozenPhase (M : NormalForms (Alg k) 4 f) (E : Endpoint k n f 4)
    (c : Vec (Alg k) (f*16)) (read : ∀ x,QuaternaryFiniteTwists.quadraticRead c x=M.mapValue x)
    (z : Vec (Alg k) (4+f)) (w : Vec (Alg k) (f+4)) :
    let P := rename (Twists.dropCoefficients (f*16) (4+f) 6) (twoEndpointResidualPolynomial M)
    let Q := rename (Twists.dropCoefficients (n*4) (Parameters f) 6) P
    (maskedFamily k n f E.openSet).geometricTwist Q (Fin.append (maskParameters E) (Fin.append c z)) w=retainedPhase M E z w := by
  intro P Q
  obtain ⟨dom,out⟩ := frozenMask M E c read z
  unfold Twists.geometricTwist retainedPhase
  rw [Phase.mk.injEq]
  exact ⟨funext fun _ ↦ dom,funext fun _ ↦ funext fun x ↦ by
    simp only [Q,P,eval_rename,Twists.dropCoefficients_read,out],rfl⟩

/-- The `Claim.fourierSupport` fibre costs on the geometric pair with both endpoint tests.
The two frame and quadratic coefficient blocks are frozen before
estimating the dimension in the remaining original parameters. -/
theorem geometricFourier_layerCosts (H : EtaleData) (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H)
    (n f a : ℕ) :
    ∃ B p₀ : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:Alg k)],p₀<ringChar k →
    ∀ (M : NormalForms (Alg k) 4 f) (E : Endpoint k n f 4),complexity E.openSet a →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ e i : ℕ,
    let D (z : Vec (Alg k) (4+f)) := (retainedPhase M E z 0).domain 0
    let S (z : Vec (Alg k) (4+f)) := {w : Vec (Alg k) (f+4) | H.rank (retainedPhase M E z w) ψ 0 i≠0}
    complexity (geometricDegreeSupport H M E ψ e i) B ∧
      ∀ z,affineDim (D z)=e → codimAtLeast (S z) (i-e) ∧
        (i=2*e → ∀ j : ℕ,(∀ C,topComponent (D z) C e →
          j≤finrank (Alg k) (outputDirections (pairCoefficients M (front (n:=f) z)) C)) → codimAtLeast (S z) j) := by
  obtain ⟨A,size⟩ := maskedSize n f a
  obtain ⟨b,p,localBound⟩ := Twists.geometricTwist_support H fourier fibre (n*4+Parameters f) 6 (f+4) A 4
  refine ⟨f*16+((4+f)+(f+4))+(n*4+(Parameters f+(f+4))+b),p,?_⟩
  intro k _ _ _ high M E openSize ψ nt e i D S
  obtain ⟨c,read⟩ := QuaternaryFiniteTwists.quadraticParameters M
  let T := maskedFamily k n f E.openSet
  let P := rename (Twists.dropCoefficients (f*16) (4+f) 6) (twoEndpointResidualPolynomial M)
  let Q := rename (Twists.dropCoefficients (n*4) (Parameters f) 6) P
  obtain ⟨cx,est⟩ := localBound k high T ψ nt (size k E openSize) (maskedFinite k n f E.openSet) Q
    ((totalDegree_rename_le ..).trans ((totalDegree_rename_le ..).trans (twoEndpointPolynomial_degrees M).1)) e i
  let Z (z : Vec (Alg k) (4+f)) := Fin.append (maskParameters E) (Fin.append c z)
  have dom (z) : T.domain (Z z)=D z := (frozenMask M E c read z).1
  have phase (z w) : T.geometricTwist Q (Z z) w=retainedPhase M E z w := frozenPhase M E c read z w
  have frozen := Twists.joint_slice_complexity (p:=Parameters f) (m:=f+4) _ cx (maskParameters E)
  have frozenBoth := Twists.joint_slice_complexity (p:=4+f) (m:=f+4) _ frozen c
  have comp : complexity (geometricDegreeSupport H M E ψ e i)
      (f*16+((4+f)+(f+4))+(n*4+(Parameters f+(f+4))+b)) := by
    change complexity (joint fun z ↦ {w | affineDim (T.domain (Z z))=e ∧ H.rank (T.geometricTwist Q (Z z) w) ψ 0 i≠0}) _ at frozenBoth
    simpa only [dom,phase,geometricDegreeSupport,D,retainedPhase] using frozenBoth
  refine ⟨comp,fun z dim ↦ ?_⟩
  have eq : S z={w | H.rank (T.geometricTwist Q (Z z) w) ψ 0 i≠0} := by
    ext w;simp only [S,phase]
  rw [eq]
  have bound := est (Z z) ((dom z) ▸ dim)
  refine ⟨bound.1,fun top j span ↦ bound.2 top j ?_⟩
  intro C hC
  change j≤finrank (Alg k) (outputDirections (T.D (Z z)) C)
  rw [show T.D (Z z)=pairCoefficients M (front (n:=f) z) from funext (frozenMask M E c read z).2]
  exact span C (dom z ▸ hC)

/-- All degree costs, for the geometric normal form of the actual original
endpoint, uniformly before the finite field and additive character. -/
theorem geometricFourierLayers_of_small (H : EtaleData) (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H)
    (rows : Claim.fourNormalRows) (n f a : ℕ) (four : 4≤f) :
    ∃ B p₀ : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:Alg k)],p₀<ringChar k →
    ∀ (M : NormalForms (Alg k) 4 f) (E : Endpoint k n f 4),M.genericallyFinite → (∀ y≠0,affineDim (M.fiber y)≤1) →
    ∀ U : Submodule (Alg k) (Vec (Alg k) 4),finrank (Alg k) U=2 → linearPoints U⊆M.base →
    (M.base \ linearPoints U).Finite → (M.base \ linearPoints U).Nonempty →
    (∀ x∈E.normalOpen,x∉U) → complexity E.openSet a → ∀ ψ : AddChar k ℂ,ψ≠1 →
    ∀ (e : Fin 5) (i : ℕ),complexity (geometricDegreeSupport H M E ψ e i) B ∧
      codimAtLeast (geometricDegreeSupport H M E ψ e i) (degreeRow f e i).2 := by
  obtain ⟨B,p,cost⟩ := geometricFourier_layerCosts H fourier fibre n f a
  refine ⟨B,p,?_⟩
  intro k _ _ _ high M E gen levels U two line fin pts off openSize ψ nt e i
  obtain ⟨comp,est⟩ := cost k high M E openSize ψ nt e i
  let D (z : Vec (Alg k) (4+f)) := (retainedPhase M E z 0).domain 0
  let S (z : Vec (Alg k) (4+f)) := {w : Vec (Alg k) (f+4) | affineDim (D z)=e.val ∧ H.rank (retainedPhase M E z w) ψ 0 i≠0}
  have grade (z) (hit : (S z).Nonempty) : affineDim (D z)=e.val := hit.choose_spec.1
  have eq (z) (hit : (S z).Nonempty) : S z={w | H.rank (retainedPhase M E z w) ψ 0 i≠0} := by
    ext w;simp only [S,Set.mem_ofPred_eq,grade z hit,true_and]
  refine ⟨comp,jointDegreeSupport_of_small rows M four levels gen U two line fin E.normalOpen off e i D S comp ?_ grade ?_ ?_⟩
  · intro z x hx
    exact ⟨⟨hx.1.1,hx.1.2.2.2⟩,hx.2⟩
  · intro z hit
    rw [eq z hit];exact (est z (grade z hit)).1
  intro top z hit span
  rw [eq z hit]
  exact (est z (grade z hit)).2 top 5 span

/-- The original-field layers for five or more independent outputs. -/
theorem geometricFourierLayers (H : EtaleData) (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H)
    (rows : Claim.fourNormalRows) (n f a : ℕ) (many : 5≤f) :
    ∃ B p₀ : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:Alg k)],p₀<ringChar k →
    ∀ (M : NormalForms (Alg k) 4 f) (E : Endpoint k n f 4),M.genericallyFinite →
    ∀ U : Submodule (Alg k) (Vec (Alg k) 4),finrank (Alg k) U=2 → linearPoints U⊆M.base →
    (M.base \ linearPoints U).Finite → (M.base \ linearPoints U).Nonempty →
    (∀ x∈E.normalOpen,x∉U) → complexity E.openSet a → ∀ ψ : AddChar k ℂ,ψ≠1 →
    ∀ (e : Fin 5) (i : ℕ),complexity (geometricDegreeSupport H M E ψ e i) B ∧
      codimAtLeast (geometricDegreeSupport H M E ψ e i) (degreeRow f e i).2 := by
  obtain ⟨B,p,estimate⟩ := geometricFourierLayers_of_small H fourier fibre rows n f a (by omega)
  refine ⟨B,p,?_⟩
  intro k _ _ _ high M E gen U two line finite pts
  exact estimate k high M E gen (smallFibres M many ⟨U,two,line,finite,pts⟩) U two line finite pts

end DimensionGrowth.LinePoint
