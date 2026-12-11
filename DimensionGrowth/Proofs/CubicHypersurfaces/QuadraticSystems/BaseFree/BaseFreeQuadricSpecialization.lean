/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricFrameTests
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.BoundaryProjection
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantModelSpecialization
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicGeometrySpecialization
import Mathlib.Algebra.MvPolynomial.Funext

/-! Geometric specialization of a full base-free normal presentation.
The variable frame, quadratic outputs and residual cubic are specialized
together. Each test is chosen over the original coefficient ring. -/

public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

/-- A geometric property of a normal system that is preserved by finitely
many zero/nonzero tests on the quadratic output coefficients. -/
abbrev NormalOutputTests (t f : ℕ) (P : (k : Type) → [Field k] → NormalForms k t f → Prop) :=
  ∀ (R : Type) [CommRing R] (Q : Fin f → Poly R t), ∃ V : Finset R,
    ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l] (α : R →+* k) (β : R →+* l),
      (∀ v∈V, α v=0 ↔ β v=0) → ∀ (M : NormalForms k t f) (N : NormalForms l t f),
      (∀ i,map α (Q i)=M.outputs i) → (∀ i,map β (Q i)=N.outputs i) → P k M → P l N

/-- Coefficient tests involving the residual cubic as well as the quadratic outputs. -/
abbrev NormalSystemTests (t f : ℕ) (P : (k : Type) → [Field k] → NormalForms k t f → Prop) :=
  ∀ (R : Type) [CommRing R] (Q : Fin f → Poly R t) (G : Poly R t), ∃ V : Finset R,
    ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l] (α : R →+* k) (β : R →+* l),
      (∀ v∈V, α v=0 ↔ β v=0) → ∀ (M : NormalForms k t f) (N : NormalForms l t f),
      (∀ i,map α (Q i)=M.outputs i) → (∀ i,map β (Q i)=N.outputs i) →
      map α G=M.residual → map β G=N.residual → P k M → P l N

private theorem normalSystemTests_of_output {t f : ℕ} {P : (k : Type) → [Field k] → NormalForms k t f → Prop}
    (tests : NormalOutputTests t f P) : NormalSystemTests t f P := by
  intro R _ Q _
  obtain ⟨V,keep⟩ := tests R Q
  exact ⟨V,fun k l _ _ _ _ α β same M N old new _ _ ↦ keep k l α β same M N old new⟩

private theorem trivialNormalOutputTests (t f : ℕ) : NormalOutputTests t f (fun _ _ _ ↦ True) := by
  intro R _ Q
  exact ⟨∅,fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ trivial⟩

/-- Transfer the chosen frame, including any additional finite coefficient
tests on its output system, in a single algebraically closed specialization. -/
theorem normalPresentation_withSystemTests {R : Type} [CommRing R] {n : ℕ} (F : Poly R n) (t f : ℕ)
    (P : (k : Type) → [Field k] → NormalForms k t f → Prop) (tests : NormalSystemTests t f P) :
    ∃ H : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ a∈H, φ a=0 ↔ ψ a=0) →
      ∀ M : NormalForms k t f, M.hasModel (map φ F) →
      ∃ N : NormalForms l t f, N.hasModel (map ψ F) ∧ (M.base=∅ → N.base=∅) ∧ (P k M → P l N) := by
  let I := (Fin (f+t) × Fin n) ⊕ (Fin f × AffineTerms t 2) ⊕ AffineTerms t 3
  let p := Fintype.card I
  let e := Fintype.equivFin I
  let A : Matrix (Fin (f+t)) (Fin n) (Poly R p) := fun i j ↦ X (e (.inl (i,j)))
  let Q (i : Fin f) := homogeneousComponent 2 (affineFromCoefficients
    (fun d : AffineTerms t 2 ↦ (X (e (.inr (.inl (i,d)))) : Poly R p)))
  let G := homogeneousComponent 3 (affineFromCoefficients
    (fun d : AffineTerms t 3 ↦ (X (e (.inr (.inr d))) : Poly R p)))
  let D := normalFramePolynomial A Q G-map (C : R →+* Poly R p) F
  obtain ⟨H₁,rank⟩ := determinantFrame_rankTests A (f+t)
  obtain ⟨H₂,indep⟩ := polynomialIndependence_reductionTests Q
  obtain ⟨H₃,zeros⟩ := jointZeros_onlyOrigin_tests Q
  obtain ⟨V,extra⟩ := tests (Poly R p) Q G
  let S₀ := ((H₁ ∪ H₂) ∪ H₃) ∪ D.support.image D.coeff
  let S := S₀ ∪ V
  obtain ⟨U,specialize⟩ := polynomialFrame_specialization S
  refine ⟨U,?_⟩
  rintro k l _ _ _ _ φ ψ same M ⟨L,onto,values⟩
  let X₀ := (splitEndpointCoordinates k f t).symm.toLinearMap.comp L
  let A₀ := X₀.toMatrix'
  let data : I → k := Sum.elim (fun v ↦ A₀ v.1 v.2)
    (Sum.elim (fun v ↦ (M.outputs v.1).coeff v.2.val) (fun d ↦ M.residual.coeff d.val))
  let x := data ∘ e.symm
  let α := eval₂Hom φ x
  have matrix : A.map α=A₀ := by
    ext i j
    change α (X (e (.inl (i,j))))=A₀ i j
    simp [α,x,data]
  have oldQ (i) : map α (Q i)=M.outputs i := by
    rw [show Q i=_ from rfl,boundary_map_homogeneousComponent,map_affineFromCoefficients]
    have coeff : (α ∘ (fun d : AffineTerms t 2 ↦ (X (e (.inr (.inl (i,d)))) : Poly R p)))=
        fun d ↦ (M.outputs i).coeff d.val := by funext j; simp [α,x,data]
    rw [coeff,affineFromCoefficients_recover _ (M.quadratic i).totalDegree_le,homogeneousComponent_eq_self (M.quadratic i)]
  have oldG : map α G=M.residual := by
    rw [show G=_ from rfl,boundary_map_homogeneousComponent,map_affineFromCoefficients]
    have coeff : (α ∘ (fun d : AffineTerms t 3 ↦ (X (e (.inr (.inr d))) : Poly R p)))=
        fun d ↦ M.residual.coeff d.val := by funext j; simp [α,x,data]
    rw [coeff,affineFromCoefficients_recover _ M.cubic.totalDegree_le,homogeneousComponent_eq_self M.cubic]
  have pol (E : Type) [Field E] (ρ : R →+* E) (z : Vec E p) :
      map (eval₂Hom ρ z) D = normalFramePolynomial (A.map (eval₂Hom ρ z))
        (fun i ↦ map (eval₂Hom ρ z) (Q i)) (map (eval₂Hom ρ z) G) - map ρ F := by
    rw [show D=_ from rfl,map_sub,normalFramePolynomial_map,MvPolynomial.map_map,
      show (eval₂Hom ρ z).comp C=ρ from RingHom.ext (fun _ ↦ eval₂_C ..)]
  have goodD : map α D=0 := by
    rw [show α=eval₂Hom φ x from rfl,pol,←show α=eval₂Hom φ x from rfl,matrix,funext oldQ,oldG,sub_eq_zero]
    apply MvPolynomial.funext
    intro w
    rw [normalFramePolynomial_eval]
    have read : (splitEndpointCoordinates k f t) (A₀ *ᵥ w) = L w := by
      rw [show A₀ *ᵥ w = X₀ w from X₀.toMatrix'_mulVec w]
      exact (splitEndpointCoordinates k f t).apply_symm_apply _
    rw [show front (n:=t) (A₀ *ᵥ w)=(L w).1 from congrArg Prod.fst read,
      show back (m:=f) (A₀ *ᵥ w)=(L w).2 from congrArg Prod.snd read]
    exact (values w).symm
  obtain ⟨y,keep⟩ := specialize k l φ ψ same x
  let β := eval₂Hom ψ y
  have agree (v) (hv : v∈S₀) : α v=0 ↔ β v=0 := keep v (Finset.mem_union_left _ hv)
  have sur : Function.Surjective A₀.mulVec := by
    intro u
    obtain ⟨w,hw⟩ := onto ((splitEndpointCoordinates k f t) u)
    exact ⟨w,(X₀.toMatrix'_mulVec w).trans ((congrArg (splitEndpointCoordinates k f t).symm hw).trans
      ((splitEndpointCoordinates k f t).symm_apply_apply _))⟩
  have oldRank : (A.map α).rank=f+t := by
    simpa only [matrix,Fintype.card_fin] using Matrix.mulVec_surjective_iff_rank_eq_card.mp sur
  have newRank := (rank k l α β (fun v h ↦ agree _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ h))))).mp oldRank
  have oldInd : LinearIndependent k (fun i ↦ map α (Q i)) := (funext oldQ).symm ▸ M.independent
  have newInd := (indep k l α β (fun v h ↦ agree _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ h))))).mp oldInd
  have clean (free : M.base=∅) (z : Vec k t) (eq : ∀ i, eval₂ α z (Q i)=0) : z=0 := by
    have hz : M.mapValue z=0 := funext fun i ↦ by
      change eval z (M.outputs i)=0
      rw [←oldQ,eval_map]; exact eq i
    exact (M.baseFree_zeroFibre free ▸ (show z∈M.fiber 0 from hz) : z∈({0} : Set (Vec k t)))
  have newClean (free : M.base=∅) : ∀ z : Vec l t, (∀ i, eval₂ β z (Q i)=0) → z=0 := (zeros k l α β (fun v h ↦ agree _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))).mp (clean free)
  have newD := coefficientTests D α β (fun v h ↦ agree v (Finset.mem_union_right _
    (by simpa only [Finset.mem_image] using h))) goodD
  let N : NormalForms l t f := ⟨fun i ↦ map β (Q i),fun i ↦ (homogeneousComponent_isHomogeneous ..).map β,
    newInd,map β G,(homogeneousComponent_isHomogeneous ..).map β⟩
  let B := A.map β
  have surB : Function.Surjective B.mulVec := Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by
    simpa only [Fintype.card_fin] using newRank)
  have form : normalFramePolynomial B N.outputs N.residual=map ψ F := sub_eq_zero.mp ((pol l ψ y).symm.trans newD)
  refine ⟨N,⟨(splitEndpointCoordinates l f t).toLinearMap.comp B.mulVecLin,
    (splitEndpointCoordinates l f t).surjective.comp surB,fun w ↦ ?_⟩,?_,
    extra k l α β (fun v hv ↦ keep v (Finset.mem_union_right _ hv)) M N oldQ (fun _ ↦ rfl) oldG rfl⟩
  · rw [←form,normalFramePolynomial_eval]
    rfl
  · intro free
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro q hq
    apply q.rep_ne_zero (newClean free q.rep (fun i ↦ ?_))
    have h := congrFun (show N.mapValue q.rep=0 from hq) i
    change eval q.rep (map β (Q i))=0 at h
    rwa [eval_map] at h

/-- Specialization of an output-only property in the chosen normal frame. -/
theorem normalPresentation_withOutputTests {R : Type} [CommRing R] {n : ℕ} (F : Poly R n) (t f : ℕ)
    (P : (k : Type) → [Field k] → NormalForms k t f → Prop) (tests : NormalOutputTests t f P) :
    ∃ H : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ a∈H, φ a=0 ↔ ψ a=0) →
      ∀ M : NormalForms k t f, M.hasModel (map φ F) →
      ∃ N : NormalForms l t f, N.hasModel (map ψ F) ∧ (M.base=∅ → N.base=∅) ∧ (P k M → P l N) :=
  normalPresentation_withSystemTests F t f P (normalSystemTests_of_output tests)

/-- The same finite coefficient tests specialize every normal presentation,
including those with geometric base points. A base-free system has a
base-free specialization on these tests. -/
theorem normalPresentation_reductionTests {R : Type} [CommRing R] {n : ℕ} (F : Poly R n) (t f : ℕ) :
    ∃ H : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ a∈H, φ a=0 ↔ ψ a=0) →
      ∀ M : NormalForms k t f, M.hasModel (map φ F) →
      ∃ N : NormalForms l t f, N.hasModel (map ψ F) ∧ (M.base=∅ → N.base=∅) := by
  obtain ⟨H,transfer⟩ := normalPresentation_withOutputTests F t f _ (trivialNormalOutputTests t f)
  refine ⟨H,?_⟩
  intro k l _ _ _ _ φ ψ same M present
  obtain ⟨N,model,free,_⟩ := transfer k l φ ψ same M present
  exact ⟨N,model,free⟩

theorem baseFreeNormal_reductionTests {R : Type} [CommRing R] {n : ℕ} (F : Poly R n) (t f : ℕ) :
    ∃ H : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ a∈H, φ a=0 ↔ ψ a=0) →
      (∃ M : NormalForms k t f, M.hasModel (map φ F) ∧ M.base=∅) →
      ∃ N : NormalForms l t f, N.hasModel (map ψ F) ∧ N.base=∅ := by
  obtain ⟨H,specialize⟩ := normalPresentation_reductionTests F t f
  refine ⟨H,?_⟩
  rintro k l _ _ _ _ φ ψ same ⟨M,present,free⟩
  obtain ⟨N,model,preserves⟩ := specialize k l φ ψ same M present
  exact ⟨N,model,preserves free⟩

/-- A bounded-norm certificate for the equation, the effective dimension,
and all geometrical properties of the frame tested by `tests`. -/
theorem normalPresentation_systemCertificate (K : Type) [Field K] [NumberField K] (n t f : ℕ)
    (C : (k : Type) → [Field k] → NormalForms k t f → Prop) (tests : NormalSystemTests t f C) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2≤T → F.IsHomogeneous 3 →
      (∀ d, integralWidth (F.coeff d : K) T) →
      let F₀ := map (algebraMap (𝓞 K) K) F
      geoForm 3 F₀ → ∀ M : NormalForms (Alg K) t f, M.hasModel (geometric F₀) →
      ∃ z : 𝓞 K, z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧
        ∀ (l : Type) [Field l] (ρ : 𝓞 K →+* l), ρ z≠0 →
          let G := map ρ F
          geoForm 3 G ∧ effective G=effective F₀ ∧ (∃ N : NormalForms (Alg l) t f, N.hasModel (geometric G) ∧ (M.base=∅ → N.base=∅) ∧ (C (Alg K) M → C (Alg l) N)) := by
  let E := AffineTerms n 3
  let e := Fintype.equivFin E
  let p := Fintype.card E
  let P := affineFromCoefficients (fun i : E ↦ (X (e i) : Poly ℤ p))
  obtain ⟨U,models⟩ := normalPresentation_withSystemTests P t f C tests
  obtain ⟨V,ranks⟩ := effectiveRank_reductionTests P
  obtain ⟨W,factors⟩ := affineIrreducibility_tests P 3 (by decide)
  let H := (U ∪ V) ∪ W
  obtain ⟨D,certificate⟩ := tests_normProduct K H
  refine ⟨D,?_⟩
  intro F T big hom width F₀ geo M model
  let a (i : Fin p) := F.coeff (e.symm i).val
  let θ := (aeval a : Poly ℤ p →ₐ[ℤ] 𝓞 K).toRingHom
  have equation : map θ P=F := by
    rw [show P=_ from rfl,map_affineFromCoefficients]
    simpa [a,θ,Function.comp_def] using affineFromCoefficients_recover F hom.totalDegree_le
  obtain ⟨z,nz,sz,keep⟩ := certificate T a big (fun i ↦ width _)
  refine ⟨z,nz,sz,?_⟩
  intro l _ ρ good G
  let g := (algebraMap K (Alg K)).comp (algebraMap (𝓞 K) K)
  let h := (algebraMap l (Alg l)).comp ρ
  have original : map (g.comp θ) P=geometric F₀ := by
    rw [←MvPolynomial.map_map,equation]; exact (MvPolynomial.map_map ..).symm
  have reduced : map (h.comp θ) P=geometric G := by
    rw [←MvPolynomial.map_map,equation]; exact (MvPolynomial.map_map ..).symm
  have same (v) (hv : v∈H) : (g.comp θ) v=0 ↔ (h.comp θ) v=0 := by
    change g (θ v)=0 ↔ algebraMap l (Alg l) (ρ (θ v))=0
    have inj : Function.Injective g := (algebraMap K (Alg K)).injective.comp RingOfIntegers.coe_injective
    rw [map_eq_zero_iff _ inj,map_eq_zero_iff _ (algebraMap l (Alg l)).injective]
    exact (keep (RingHom.ker ρ) good v hv).symm
  have irreducible := factors (Alg K) (Alg l) (g.comp θ) (h.comp θ) (fun _ ha ↦ same _ (Finset.mem_union_right _ ha))
  have eqRank := ranks (Alg K) (Alg l) (g.comp θ) (h.comp θ) (fun _ ha ↦ same _ (Finset.mem_union_left _
    (Finset.mem_union_right _ ha)))
  have image := models (Alg K) (Alg l) (g.comp θ) (h.comp θ) (fun _ ha ↦ same _ (Finset.mem_union_left _
    (Finset.mem_union_left _ ha)))
  rw [original,reduced] at irreducible eqRank image
  exact ⟨⟨hom.map ρ,(irreducible ((geo.1.map _).totalDegree geo.2.ne_zero) geo.2).2⟩,
    (effective_baseChange (E:=Alg l) G).symm.trans (eqRank.symm.trans (effective_baseChange (E:=Alg K) F₀)),image M model⟩

/-- A norm certificate for a geometric property of just the outputs. -/
theorem normalPresentation_outputCertificate (K : Type) [Field K] [NumberField K] (n t f : ℕ)
    (C : (k : Type) → [Field k] → NormalForms k t f → Prop) (tests : NormalOutputTests t f C) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2≤T → F.IsHomogeneous 3 →
      (∀ d, integralWidth (F.coeff d : K) T) →
      let F₀ := map (algebraMap (𝓞 K) K) F
      geoForm 3 F₀ → ∀ M : NormalForms (Alg K) t f, M.hasModel (geometric F₀) →
      ∃ z : 𝓞 K, z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧
        ∀ (l : Type) [Field l] (ρ : 𝓞 K →+* l), ρ z≠0 →
          let G := map ρ F
          geoForm 3 G ∧ effective G=effective F₀ ∧ (∃ N : NormalForms (Alg l) t f, N.hasModel (geometric G) ∧ (M.base=∅ → N.base=∅) ∧ (C (Alg K) M → C (Alg l) N)) :=
  normalPresentation_systemCertificate K n t f C (normalSystemTests_of_output tests)

/-- One algebraic integer works for a geometric normal presentation, even
when there is a common projective zero. Its norm bound is chosen before the
coefficients and the presentation. -/
theorem normalPresentation_reductionCertificate (K : Type) [Field K] [NumberField K] (n t f : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2≤T → F.IsHomogeneous 3 →
      (∀ d, integralWidth (F.coeff d : K) T) →
      let F₀ := map (algebraMap (𝓞 K) K) F
      geoForm 3 F₀ → ∀ M : NormalForms (Alg K) t f, M.hasModel (geometric F₀) →
      ∃ z : 𝓞 K, z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧
        ∀ (l : Type) [Field l] (ρ : 𝓞 K →+* l), ρ z≠0 →
          let G := map ρ F
          geoForm 3 G ∧ effective G=effective F₀ ∧ (∃ N : NormalForms (Alg l) t f, N.hasModel (geometric G) ∧ (M.base=∅ → N.base=∅)) := by
  obtain ⟨D,cert⟩ := normalPresentation_outputCertificate K n t f _ (trivialNormalOutputTests t f)
  refine ⟨D,?_⟩
  intro F T big hom width F₀ geo M model
  obtain ⟨z,nz,sz,good⟩ := cert F T big hom width geo M model
  refine ⟨z,nz,sz,?_⟩
  intro l _ ρ nz'
  obtain ⟨irreducible,rank,N,present,free,_⟩ := good l ρ nz'
  exact ⟨irreducible,rank,N,present,free⟩

/-- One algebraic integer of bounded norm preserves a geometric base-free
normal model at every residue map avoiding it, together with integrality
of the cubic and its effective dimension. -/
theorem baseFreeNormal_reductionCertificate (K : Type) [Field K] [NumberField K] (n t f : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2≤T → F.IsHomogeneous 3 →
      (∀ d, integralWidth (F.coeff d : K) T) →
      let F₀ := map (algebraMap (𝓞 K) K) F
      geoForm 3 F₀ → geomNormal F₀ t f (fun M ↦ M.base=∅) →
      ∃ z : 𝓞 K, z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧
        ∀ (l : Type) [Field l] (ρ : 𝓞 K →+* l), ρ z≠0 →
          let G := map ρ F
          geoForm 3 G ∧ effective G=effective F₀ ∧ geomNormal G t f (fun M ↦ M.base=∅) := by
  obtain ⟨D,certificate⟩ := normalPresentation_reductionCertificate K n t f
  refine ⟨D,?_⟩
  rintro F T big hom width F₀ geo ⟨M,model,free⟩
  obtain ⟨z,nz,sz,keep⟩ := certificate F T big hom width geo M model
  refine ⟨z,nz,sz,?_⟩
  intro l _ ρ good G
  obtain ⟨irreducible,rank,N,present,same⟩ := keep l ρ good
  exact ⟨irreducible,rank,N,present,same free⟩

end DimensionGrowth
