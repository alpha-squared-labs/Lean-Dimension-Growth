/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldNormalPlaneImage
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernaryImageEquation
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! Four independent ternary quadrics cut out an irreducible image
surface of degree at most four in projective three-space. Its coordinate
ideal is principal by dimension. Already the eleventh graded piece
separates a quintic hypersurface from the image of a quadratic map.
Dominant restriction transfers the entire ideal to four quaternary outputs. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k]

omit [CharZero k] in
/-- The degree-`t` Hilbert function of the image ring is precisely
the dimension of the homogeneous source polynomials after substitution. -/
theorem polynomialOutput_gradedFinrank {n m : ℕ} (Q : Fin m → Poly k n) (t : ℕ) :
    hilbertFunction (RingHom.ker (aeval (R:=k) Q).toRingHom) t =
      finrank k ((homogeneousSubmodule (Fin m) k t).map (aeval (R:=k) Q).toLinearMap) := by
  let φ := aeval (R:=k) Q
  let I := RingHom.ker φ.toRingHom
  let U := (homogeneousSubmodule (Fin m) k t).map (Ideal.Quotient.mkₐ k I).toLinearMap
  let f := Ideal.kerLiftAlg φ
  let e : U ≃ₗ[k] U.map f.toLinearMap := Submodule.equivMapOfInjective f.toLinearMap (Ideal.kerLiftAlg_injective φ) U
  have image : U.map f.toLinearMap=(homogeneousSubmodule (Fin m) k t).map φ.toLinearMap := by
    ext z
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      exact ⟨p,hp,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨Ideal.Quotient.mk I p,⟨p,hp,rfl⟩,rfl⟩
  change finrank k U = _
  have eq : finrank k U=finrank k (U.map f.toLinearMap) := e.finrank_eq
  rw [eq,image]

omit [CharZero k] in
private theorem ternaryQuadratic_hilbertBound (Q : Fin 4 → Poly k 3) (quad : ∀ i,(Q i).IsHomogeneous 2) :
    hilbertFunction (RingHom.ker (aeval (R:=k) Q).toRingHom) 11 ≤ 276 := by
  have incl : (homogeneousSubmodule (Fin 4) k 11).map (aeval (R:=k) Q).toLinearMap ≤ homogeneousSubmodule (Fin 3) k 22 := by
    rintro _ ⟨p,hp,rfl⟩
    exact IsHomogeneous.aeval hp Q quad
  rw [polynomialOutput_gradedFinrank]
  apply (Submodule.finrank_mono incl).trans
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose,Fintype.card_fin,Nat.multichoose_eq]
  decide

/-- The complete ideal, degree and irreducible equation of the image
surface of four independent plane conics. -/
theorem fourTernary_imageSurfaceEquation (Q : Fin 4 → Poly k 3) (quad : ∀ i,(Q i).IsHomogeneous 2)
    (ind : LinearIndependent k Q) : ∃ (d : ℕ) (P : Poly k 4), 2≤d ∧ d≤4 ∧
      P.IsHomogeneous d ∧ Irreducible P ∧ RingHom.ker (aeval (R:=k) Q).toRingHom=Ideal.span {P} ∧
      DimDegree (RingHom.ker (aeval (R:=k) Q).toRingHom) 2 d := by
  classical
  let I := RingHom.ker (aeval (R:=k) Q).toRingHom
  obtain ⟨g,ng,generic⟩ := fourQuadrics_genericJacobian Q quad ind (by decide)
  obtain ⟨x,test⟩ : ∃ x : Vec k 3, eval x g≠0 := by
    by_contra! van
    exact ng (MvPolynomial.funext fun x ↦ (van x).trans (map_zero _).symm)
  have dim : ringKrullDim (Poly k 4 ⧸ I)=3 := by
    have h := polynomialImage_dimension_of_jacobian Q
      (fun y ↦ (jacobian Q y).rank_le_card_width.trans_eq (Fintype.card_fin _)) ⟨x,generic x test⟩
    rwa [affineDim,polynomialOutput_relationIdeal] at h
  obtain ⟨d,P,lo,hi,hom,irr,rel,_⟩ := fourTernary_outputEquation Q quad ind
  let J := Ideal.span {P}
  let : J.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  have incl : J≤I := (Ideal.span_singleton_le_iff_mem _).mpr rel
  have same : J=I := by
    by_contra ne
    obtain ⟨g,hi,hj⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne incl ne)
    have ng : Ideal.Quotient.mk J g≠0 := fun h ↦ hj (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have one := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor incl) (Ideal.Quotient.factor_surjective incl)
      (mem_nonZeroDivisors_of_ne_zero ng)
      (show Ideal.Quotient.factor incl (Ideal.Quotient.mk J g)=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hi)
    have two := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero irr.ne_zero)
    have both : ringKrullDim (Poly k 4 ⧸ I)+1+1 ≤ ringKrullDim (Poly k 4) := (add_le_add_left one 1).trans two
    rw [dim,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field,zero_add,Nat.card_fin] at both
    norm_num at both
  have bound := ternaryQuadratic_hilbertBound Q quad
  change hilbertFunction I 11≤276 at bound
  rw [←same] at bound
  have exactDim := hypersurface_hilbertFunction (N:=3) hom irr.ne_zero 11 (by omega)
  change hilbertFunction J 11+(11-d+3).choose 3=364 at exactDim
  have sharp : d≤4 := by
    by_contra! large
    have binom : (11-d+3).choose 3≤84 := Nat.choose_le_choose 3 (show 11-d+3≤9 by omega)
    omega
  refine ⟨d,P,lo,sharp,hom,irr,same.symm,?_⟩
  change DimDegree I 2 d
  rw [←same]
  exact hypersurface_dimDegree (d:=2) hom irr.ne_zero (by omega)

/-- For four quaternary outputs of Jacobian rank at most three the
projective image has degree two, three or four. All equations of the
original normal system are multiples of the displayed form. -/
theorem quaternaryNormal_fourOutputSurface (M : NormalForms k 4 4) (upper : ∀ y,(jacobian M.outputs y).rank≤3) :
    ∃ (d : ℕ) (P : Poly k 4), 2≤d ∧ d≤4 ∧ P.IsHomogeneous d ∧ Irreducible P ∧
      RingHom.ker (aeval (R:=k) M.outputs).toRingHom=Ideal.span {P} ∧
      DimDegree (RingHom.ker (aeval (R:=k) M.outputs).toRingHom) 2 d := by
  obtain ⟨E,_,ind,transfer⟩ := quaternaryNormal_dominantPlane M (by decide) upper
  let Q (i) := linearPullback E (M.outputs i)
  obtain ⟨d,P,lo,hi,hom,irr,ker,degree⟩ := fourTernary_imageSurfaceEquation Q
    (fun i ↦ homogeneous_linearPullback E (M.quadratic i)) ind
  have same : RingHom.ker (aeval (R:=k) Q).toRingHom=RingHom.ker (aeval (R:=k) M.outputs).toRingHom :=
    Ideal.ext transfer
  exact ⟨d,P,lo,hi,hom,irr,same ▸ ker,same ▸ degree⟩

end DimensionGrowth
