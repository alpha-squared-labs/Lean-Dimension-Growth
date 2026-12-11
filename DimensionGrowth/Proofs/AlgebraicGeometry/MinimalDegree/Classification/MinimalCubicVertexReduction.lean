/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalCubicMatrixVertex
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeCylinder
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientInnerProjectionDegree
import all DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientOuterProjection
import all DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.QuotientSingularComponents
import all DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.BirationalPlaneSections

/-! Removing vertex directions leaves precisely the low-dimensional
cubic classification. The base retains the embedded cubic degree
and spans its own ambient space. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n d δ : ℕ}

omit [CharZero k] in
/-- A translation axis splits off in a linear frame, preserving the
embedded degree, primality, and spanning property of the section. -/
theorem spanningCone_vertexSection {S : Set (Vec k (n+1))} (closed : closedCone S)
    (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S=⊤) (degree : coneDegree S (d+1) δ)
    (v : Vec k (n+1)) (nz : v≠0) (move : ∀ a : k,∀ x∈S,x+a • v∈S) :
    ∃ B : Set (Vec k n), closedCone B ∧ (vanishingIdeal k B).IsPrime ∧ Submodule.span k B=⊤ ∧
      coneDegree B d δ ∧ ∃ E : Vec k (n+1) ≃ₗ[k] Vec k (n+1), E ⁻¹' S=Fin.tail ⁻¹' B := by
  obtain ⟨E,axis⟩ := coordinatePointFrame v nz
  let T := E ⁻¹' S
  let h := (Fin.consLinearEquiv k (fun _ : Fin (n+1) ↦ k)).toLinearMap.comp (LinearMap.inr k k (Vec k n))
  let tail := LinearMap.funLeft k k (Fin.succ : Fin n → Fin (n+1))
  let B := h ⁻¹' T
  have imageT : E.symm.toLinearMap '' S=T := by
    ext x
    exact ⟨fun ⟨y,hy,eq⟩ ↦ by rw [←eq]; simpa [T] using hy,fun hx ↦ ⟨E x,hx,E.symm_apply_apply x⟩⟩
  have closedT := closedCone_preimage E.toLinearMap closed
  have primeT : (vanishingIdeal k T).IsPrime := imageT ▸ linearImage_primeIdeal E.symm.toLinearMap S prime
  have spanT : Submodule.span k T=⊤ := by rw [←imageT,←Submodule.map_span,span,Submodule.map_top]; exact E.symm.range
  have degT : coneDegree T (d+1) δ := by
    change DimDegree (vanishingIdeal k (E ⁻¹' S)) _ _
    rw [vanishingIdeal_preimage_linearFrame]
    exact linearChangeIdeal_dimDegree E degree
  have projT := spanningCone_projectiveIdeal closedT primeT spanT (Nat.succ_pos n)
  have same (x : Vec k (n+1)) : x∈T ↔ h (tail x)∈T := by
    have split : x=h (tail x)+x 0 • Pi.single 0 1 := by
      funext i
      cases i using Fin.cases <;> simp [h,tail,Fin.succ_ne_zero]
    constructor
    · intro hx
      have p := move (-(x 0)) (E x) hx
      change E (h (tail x))∈S
      have id : E (h (tail x))=E x+ -(x 0) • v := by
        conv_rhs => lhs; rw [split,E.map_add,E.map_smul,axis]
        simp
      exact id ▸ p
    · intro hx
      change E x∈S
      rw [split,E.map_add,E.map_smul,axis]
      exact move (x 0) _ hx
  have cyl : T=Fin.tail ⁻¹' B := Set.ext same
  have onto : Function.Surjective tail := fun x ↦ ⟨Fin.cons (α:=fun _ : Fin (n+1) ↦ k) 0 x,rfl⟩
  have image : tail '' T=B := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩; exact (same y).mp hy
    · intro hx; obtain ⟨y,rfl⟩ := onto x; exact ⟨y,(same y).mpr hx,rfl⟩
  have closedB : closedCone B := closedCone_preimage h closedT
  have primeB : (vanishingIdeal k B).IsPrime := image ▸ linearImage_primeIdeal tail T primeT
  have spanB : Submodule.span k B=⊤ := by
    rw [←image,←Submodule.map_span,spanT,Submodule.map_top]; exact LinearMap.range_eq_top.mpr onto
  have point : B.Nonempty := Set.ne_empty_iff_nonempty.mp fun empty ↦ primeB.ne_top (by rw [empty,vanishingIdeal_empty])
  exact ⟨B,closedB,primeB,spanB,cylinder_baseDimDegree B point (cyl ▸ projT) (cyl ▸ degT),E,cyl⟩

omit [CharZero k] in
/-- A scroll presentation of a section complementary to a specified
translation axis lifts to a scroll presentation of the original cone. -/
theorem spanningCone_splitVertex {S : Set (Vec k (n+1))} (closed : closedCone S)
    (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S=⊤) (degree : coneDegree S (d+1) δ)
    (v : Vec k (n+1)) (nz : v≠0) (move : ∀ a : k,∀ x∈S,x+a • v∈S) :
    ∃ B : Set (Vec k n), closedCone B ∧ (vanishingIdeal k B).IsPrime ∧ Submodule.span k B=⊤ ∧
      coneDegree B d δ ∧ (scroll B → scroll S) := by
  obtain ⟨B,cl,p,sp,deg,E,cyl⟩ := spanningCone_vertexSection closed prime span degree v nz move
  refine ⟨B,cl,p,sp,deg,fun model ↦ ?_⟩
  exact scroll_of_preimage_frame S E (cyl.symm ▸ scroll_cylinder model)

/-- Once the cubic surfaces and threefolds of minimal degree are
classified, the same holds in every projective dimension. -/
theorem minimalCubic_scroll_of_surfaceThreefold
    (small : ∀ t : ℕ, 2≤t → t≤3 → ∀ S : Set (Vec k (t+3)), closedCone S →
      (vanishingIdeal k S).IsPrime → Submodule.span k S=⊤ → coneDegree S t 3 → scroll S)
    (d : ℕ) (S : Set (Vec k (d+3))) (closed : closedCone S) (prime : (vanishingIdeal k S).IsPrime)
    (span : Submodule.span k S=⊤) (degree : coneDegree S d 3) (dim : 2≤d) : scroll S := by
  induction d with
  | zero => omega
  | succ t ih =>
    by_cases low : t+1≤3
    · exact small _ dim low S closed prime span degree
    have pi := spanningCone_projectiveIdeal closed prime span (by omega)
    obtain ⟨U,rank,stable⟩ := minimalCubic_vertexTranslations _ pi (by rw [closed.1]; exact span) degree
    have nb : U≠⊥ := by rintro rfl; rw [finrank_bot] at rank; omega
    obtain ⟨v,hv,nv⟩ := (Submodule.ne_bot_iff _).mp nb
    have move (a : k) (x) (hx : x∈S) : x+a • v∈S := by
      rw [←closed.1] at hx ⊢; exact stable _ (U.smul_mem a hv) _ hx
    obtain ⟨B,c,p,s,g,lift⟩ := spanningCone_splitVertex (n:=t+3) closed prime span degree v nv move
    exact lift (ih B c p s g (by omega))

end DimensionGrowth
