/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ConjugatePolarProperTrace
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent
import DimensionGrowth.Proofs.Algebra.FieldExtensions.ConjugateBoundaryFactors
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionSecondPlane
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceSplitTraceWitness
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldBadHyperplanes
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars

/-! An actual original direction in the section vertex, outside the
common radical, cuts a second hyperplane over the ground field.
Its trace with the fixed hyperplane is proper on the boundary cubic. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private theorem normalFlag_secondFactorHits {k : Type} [Field k] [CharZero k] {n r : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H r)
    {h a b : Vec k n} (inside : h∈S) (outside : h∉A) (ann : ∀ x ∈ H, a ⬝ᵥ x=0)
    (factor : polar F h=linForm a*linForm b) : ∃ x∈S, b ⬝ᵥ x≠0 := by
  by_contra! van
  obtain ⟨_,sh,_,y,Q,ny,sym,_,grad,rad,_⟩ := flag
  apply outside
  refine (Set.ext_iff.mp rad h).mpr ⟨inside,?_⟩
  intro x hx
  have zero : hessian F h *ᵥ x=0 := by
    rw [← cubicHessianMap_apply hom]
    let M := quadricHessian k n (polar F h)
    have rows := (quadricHessian_spec (cubicPolar_homogeneous hom h)).2.1
    have form (v : Vec k n) : eval x (linForm v)=v ⬝ᵥ x := by simp [linForm,dotProduct]
    funext i
    change M i ⬝ᵥ x=0
    rw [← form,show linForm (M i)=pderiv i (polar F h) from (rows i).symm,factor,pderiv_mul]
    simp [form,ann x (sh hx),van x hx]
  rw [cubicHessian_mul_swap hom,normalGradient_hessianPair hom sym grad hx inside] at zero
  exact (mul_eq_zero.mp ((smul_eq_zero.mp zero).resolve_right ny)).resolve_left (NeZero.ne (2:k))

/-- The arithmetic trace and factor in the original field. Both
factor hyperplanes are proper and the boundary polynomial has an
original nonzero value on their intersection. -/
theorem conjugateRadicals_groundSecondFactor {K : Type} [Field K] [NumberField K] {n r : ℕ} {F : Poly K n}
    (cubic : geoForm 3 F) (cod : singularCodim F 3) (H I D : Submodule K (Vec K n))
    {A A' S S' : Submodule (Alg K) (Vec (Alg K) n)}
    (flag : normalFlag (geometric F) A S (baseSpace H) r) (flag' : normalFlag (geometric F) A' S' (baseSpace H) r)
    (cross : A ≤ S ⊓ S') (cross' : A' ≤ S ⊓ S')
    (codOne : finrank (Alg K) (S ⊔ S' : Submodule (Alg K) (Vec (Alg K) n))+1=finrank (Alg K) (baseSpace H))
    (inter : baseSpace I=A ⊓ A') (sum : baseSpace D=A ⊔ A') (σ : Alg K ≃ₐ[K] Alg K)
    (conj : extendVec (n:=n) σ.toRingHom '' (A : Set (Vec (Alg K) n)) = (A' : Set _))
    {h : Vec K n} (mem : h∈D ⊓ sectionVertexSpace F H) (off : h∉I) (a : Vec K n) (na : a≠0)
    (ker : (dotProductEquiv K _ a).ker=H) :
    ∃ b : Vec K n, b≠0 ∧ polar F h=linForm a*linForm b ∧
      ¬(dotProductEquiv K _ b).ker ≤ H ∧ ∃ x∈(dotProductEquiv K _ b).ker ⊓ H, eval x F≠0 := by
  let ι := algebraMap K (Alg K)
  let lift := extendVec (n:=n) ι
  have dimH : finrank K H+1=n := baseSpace_finrank H ▸ flag.2.2.1
  obtain ⟨L,factors⟩ := invariantSection_polarFactorMap cubic.1 (sectionVertex_invariant F H dimH) a na ker
  let b := L ⟨h,mem.2⟩
  have fac : polar F h=linForm a*linForm b := factors ⟨h,mem.2⟩
  have fGeom : polar (geometric F) (lift h)=linForm (lift a)*linForm (lift b) := by
    have pol : polar (geometric F) (lift h)=geometric (polar F h) := by
      simp only [geometric,lift,ι,polar,smul_eq_C_mul,map_sum,map_mul,MvPolynomial.map_C,pderiv_map,extendVec]
    rw [pol,fac]; simp [geometric,lift,ι,linForm,extendVec]
  have aspect : baseSpace H=(dotProductEquiv (Alg K) _ (lift a)).ker := ker ▸ normalKernel_baseChange na
  have ah (x) (hx : x∈baseSpace H) : lift a ⬝ᵥ x=0 := show x∈(dotProductEquiv (Alg K) _ (lift a)).ker from aspect ▸ hx
  have dmem : lift h∈baseSpace D := Submodule.subset_span ⟨h,mem.1,rfl⟩
  have inBoth := (show A ⊔ A' ≤ S ⊓ S' from sup_le cross cross') (show lift h∈A ⊔ A' from sum ▸ dmem)
  obtain ⟨offA,offB⟩ := conjugateRadicals_ground_outsideBoth I A A' inter σ conj off
  have hit := normalFlag_secondFactorHits (cubic.1.map ι) flag inBoth.1 offA ah fGeom
  have hit' := normalFlag_secondFactorHits (cubic.1.map ι) flag' inBoth.2 offB ah fGeom
  obtain ⟨s,hs,active⟩ := hit
  have nb : b≠0 := by
    intro eq
    have z : lift b=0 := funext fun i ↦ (congrArg ι (congrFun eq i)).trans ι.map_zero
    exact active (z ▸ zero_dotProduct s)
  let J := (dotProductEquiv K _ b).ker
  have dimJ : finrank K J+1=n := by
    simpa only [J,finrank_fin_fun] using (dotProductEquiv K _ b).finrank_ker_add_one_of_ne_zero ((dotProductEquiv K _).map_ne_zero_iff.mpr nb)
  have jb : baseSpace J=(dotProductEquiv (Alg K) _ (lift b)).ker := normalKernel_baseChange nb
  refine ⟨b,nb,fac,fun incl ↦ ?_,?_⟩
  · have same : J=H := Submodule.eq_of_le_of_finrank_eq incl (by change finrank K J=finrank K H; omega)
    exact active (show s∈(dotProductEquiv (Alg K) _ (lift b)).ker from jb ▸ (show s∈baseSpace J from same ▸ flag.2.1 hs))
  · by_contra! van
    obtain ⟨x,xh,zero,nonzero⟩ := conjugatePolar_properSecondTrace cubic.1 cod flag flag' codOne (lift b) ⟨s,hs,active⟩ hit'
    apply nonzero (baseSpace_vanishesOn (J ⊓ H) F van x ?_)
    rw [baseSpace_intersection,jb]
    exact ⟨zero,xh⟩

end DimensionGrowth
