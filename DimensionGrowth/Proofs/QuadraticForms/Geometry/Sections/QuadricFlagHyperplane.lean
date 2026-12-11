/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Uniqueness of the normal hyperplane once it contains a second
quadric span. Only the cubic Hessian and the two transverse flags enter. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] {n : ℕ}

/-- An isotropic subspace I of a possibly degenerate form on T has
twice its dimension bounded by the sum of the dimensions of T and
of the radical. -/
theorem restrictedMatrix_isotropicDimension (Q : Mat k n) (I T : Submodule k (Vec k n))
    (incl : I ≤ T) (isotropic : ∀ x ∈ I, ∀ z ∈ I, z ⬝ᵥ Q *ᵥ x = 0) :
    finrank k I + finrank k I ≤ finrank k T + finrank k (restrictedMatrixRadical Q T) := by
  let U := I.comap T.subtype
  let f : I →ₗ[k] Dual k T := (T.subtype.dualMap.comp (dotProductEquiv k (Fin n)).toLinearMap).comp
    (Q.mulVecLin.comp I.subtype)
  have range : LinearMap.range f ≤ U.dualAnnihilator := by
    rintro _ ⟨x,rfl⟩
    apply (U.mem_dualAnnihilator _).mpr
    exact fun z hz ↦ (dotProduct_comm _ _).trans (isotropic _ x.property z.val hz)
  have ker : f.ker.map I.subtype ≤ restrictedMatrixRadical Q T := by
    rintro _ ⟨x,van,rfl⟩
    apply (mem_restrictedMatrixRadical ..).mpr
    refine ⟨incl x.property,fun z hz ↦ ?_⟩
    exact (dotProduct_comm _ _).trans (DFunLike.congr_fun (show f x = 0 from van) (⟨z,hz⟩ : T))
  have dom := (Submodule.comapSubtypeEquivOfLe incl).finrank_eq
  have upper := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have rk := f.finrank_range_add_finrank_ker
  have r := Submodule.finrank_mono range
  have a := Submodule.finrank_mono ker
  rw [Submodule.finrank_map_subtype_eq] at a
  change finrank k U = finrank k I at dom
  omega

/-- In a cubic with S of codimension two in its normal hyperplane
H, any second transverse quadric span T contained in H, of rank
at least three, has the very same normal hyperplane. -/
theorem quadricNormalFlags_sameHyperplane [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H A' T H' : Submodule k (Vec k n)} {R R' : ℕ}
    (one : normalFlag F A S H R) (two : normalFlag F A' T H' R')
    (small : finrank k H ≤ finrank k S + 2) (rank : 3 ≤ R') (inside : T ≤ H) : H' = H := by
  obtain ⟨_,sh,dim,y,Q,_,sym,hy,grad,_,_⟩ := one
  obtain ⟨_,th,dim',b,P,_,sym',hb,grad',rad,rank'⟩ := two
  let I := S ⊓ T
  have meet := S.finrank_sup_add_finrank_inf_eq T
  change finrank k (S ⊔ T : Submodule k (Vec k n)) + finrank k I = _ at meet
  have wH : S ⊔ T ≤ H := sup_le sh inside
  have wdim := Submodule.finrank_mono wH
  have normal (v : Vec k n) (hv : v ∈ H) : v ⬝ᵥ y = 0 :=
    (dotProduct_comm _ _).trans (show v ∈ {x | dot y x=0} from hy ▸ hv)
  have nonzero (v : Vec k n) (out : v ∉ H') : v ⬝ᵥ b ≠ 0 := fun eq ↦
    out ((Set.ext_iff.mp hb v).mpr ((dotProduct_comm _ _).trans eq))
  have sH' : S ≤ H' := by
    intro v hv
    by_contra out
    have sub : I ≤ A' := by
      intro z hz
      change z ∈ (A' : Set _)
      rw [rad]
      refine ⟨hz.2,fun x hx ↦ ?_⟩
      have lhs := cubicHessian_triple_swap hom x v z
      rw [cubicHessian_mul_swap hom x z,normalGradient_hessianPair hom sym' grad' hz.2 hx,
        normalGradient_hessianPair hom sym grad hv hz.1,dotProduct_smul,dotProduct_smul,
        smul_eq_mul,smul_eq_mul,normal x (inside hx),mul_zero] at lhs
      have van := (mul_eq_zero.mp ((mul_eq_zero.mp lhs).resolve_right (nonzero v out))).resolve_left
        (NeZero.ne (2:k))
      exact sym'.dotProduct_mulVec_comm.trans van
    have := Submodule.finrank_mono sub
    omega
  by_contra distinct
  have sameRank : finrank k H = finrank k H' := by omega
  have smaller : S ⊔ T < H := lt_of_le_of_ne wH (fun eq ↦
    distinct (Submodule.eq_of_le_of_finrank_eq (eq ▸ sup_le sH' th) sameRank).symm)
  have strict := Submodule.finrank_lt_finrank_of_lt smaller
  obtain ⟨v,hv,out⟩ := Set.not_subset.mp (show ¬ (H : Set (Vec k n)) ⊆ (H' : Set (Vec k n)) from fun le ↦
    distinct (Submodule.eq_of_le_of_finrank_eq le sameRank).symm)
  have isotropic (x : Vec k n) (hx : x ∈ I) (z : Vec k n) (hz : z ∈ I) :
      z ⬝ᵥ P *ᵥ x = 0 := by
    have eq : (2*(z ⬝ᵥ P *ᵥ x)) • b = (2*(z ⬝ᵥ Q *ᵥ x)) • y :=
      (normalGradient_hessianPair hom sym' grad' hz.2 hx.2).symm.trans
      (normalGradient_hessianPair hom sym grad hz.1 hx.1)
    have proj := congrArg (fun w ↦ v ⬝ᵥ w) eq
    simp only [dotProduct_smul,smul_eq_mul,normal v hv,mul_zero] at proj
    exact (mul_eq_zero.mp ((mul_eq_zero.mp proj).resolve_right (nonzero v out))).resolve_left (NeZero.ne (2:k))
  have iso := restrictedMatrix_isotropicDimension P I T inf_le_right isotropic
  have trueRad : restrictedMatrixRadical P T = A' := by
    ext x
    change x ∈ restrictedMatrixRadical P T ↔ x ∈ (A' : Set _)
    rw [rad]
    exact mem_restrictedMatrixRadical P T x
  rw [trueRad] at iso
  omega

end DimensionGrowth
