/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalCentreColumns
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputLift
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayCompatibleScales
import Mathlib.FieldTheory.Finiteness

/-! On a fixed nonsingular principal minor, every tangent vector has
a unique decomposition into the selected coordinate subspace and the
radical. The full compatible tangent integral factors exactly. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil
variable {k : Type} [Field k] {N r : ℕ}

private theorem principal_decomp (A : Mat k N) (I : Fin r ↪ Fin N) (rank : A.rank=r)
    (minor : (A.submatrix I I).det≠0) :
    Function.Bijective (fun z : Vec k r × A.mulVecLin.ker ↦ binaryColumnMap I z.1+z.2.val) := by
  let B := A.submatrix I I
  let C := A.submatrix id I
  let J := binaryColumnMap (k:=k) I
  have read (y : Vec k r) : A *ᵥ J y=C *ᵥ y := binaryColumnMap_mulVec I id A y
  have cut (y : Vec k r) : (A *ᵥ J y) ∘ I=B *ᵥ y := binaryColumnMap_mulVec I I A y
  have inj : Function.Injective B.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr minor))
  constructor
  · rintro ⟨x,kx⟩ ⟨y,ky⟩ eq
    change J x+kx.val=J y+ky.val at eq
    have a := congrArg (fun v ↦ (A *ᵥ v) ∘ I) eq
    simp only [mulVec_add,show A *ᵥ kx.val=0 from kx.property,show A *ᵥ ky.val=0 from ky.property,add_zero,cut] at a
    have xy := inj a
    subst y
    exact Prod.ext rfl (Subtype.ext (add_left_cancel eq))
  · intro x
    have mem : A *ᵥ x∈C.mulVecLin.range := principalColumnRange A I rank minor ▸ (show A *ᵥ x∈A.mulVecLin.range from ⟨x,rfl⟩)
    obtain ⟨y,hy⟩ := mem
    have ker : x-J y∈A.mulVecLin.ker := by
      change A *ᵥ (x-J y)=0
      rw [mulVec_sub,read];exact sub_eq_zero.mpr hy.symm
    exact ⟨⟨y,⟨x-J y,ker⟩⟩,add_sub_cancel ..⟩

/-- The fixed complement gives a single rank-r determinant character
independent of the moving radical frames. -/
theorem principalGaussIntegral [Fintype k] (A : Mat k N) (sym : A.IsSymm)
    (I : Fin r ↪ Fin N) (rank : A.rank=r) (minor : (A.submatrix I I).det≠0)
    (ψ : AddChar k ℂ) (σ c : k) (v : Vec k N) (compatible : v∈A.mulVecLin.range) :
    (∑ x : Vec k N,ψ (σ*quad A x+dot v x+c))=(Fintype.card k:ℂ)^(N-r)*
      ∑ y : Vec k r,ψ (σ*quad (A.submatrix I I) y+dot (v ∘ I) y+c) := by
  let U := A.mulVecLin.ker
  let J := binaryColumnMap (k:=k) I
  let g : Vec k r × U → Vec k N := fun z ↦ J z.1+z.2.val
  let e := Equiv.ofBijective g (principal_decomp A I rank minor)
  obtain ⟨w,hw⟩ := compatible
  have vanish (a : U) : v ⬝ᵥ a.val=0 := by
    rw [←hw,dotProduct_comm];change a.val ⬝ᵥ A *ᵥ w=0
    rw [sym.dotProduct_mulVec_comm,show A *ᵥ a.val=0 from a.property,dotProduct_zero]
  have val (y : Vec k r) (a : U) : quad A (g (y,a))=quad (A.submatrix I I) y := by
    change (J y+a.val) ⬝ᵥ A *ᵥ (J y+a.val)=_
    rw [mulVec_add,show A *ᵥ a.val=0 from a.property,add_zero,add_dotProduct,sym.dotProduct_mulVec_comm (x:=a.val),
      show A *ᵥ a.val=0 from a.property,dotProduct_zero,add_zero];exact binaryColumnMap_pair I A y y
  have linear (y : Vec k r) (a : U) : dot v (g (y,a))=dot (v ∘ I) y := by
    change v ⬝ᵥ (J y+a.val)=_
    rw [dotProduct_add,vanish,add_zero];exact binaryColumnMap_dot I _ _
  have size := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,rank,finrank_fin_fun] at size
  have count : Fintype.card U=(Fintype.card k)^(N-r) := by
    rw [Module.card_eq_pow_finrank (K:=k),show finrank k U=N-r by dsimp [U];omega]
  rw [←e.sum_comp,Fintype.sum_prod_type]
  change (∑ y : Vec k r,∑ a : U,ψ (σ*quad A (g (y,a))+dot v (g (y,a))+c))=_
  simp only [val,linear,sum_const,nsmul_eq_mul,card_univ,count,Nat.cast_pow,mul_sum]

end DimensionGrowth.MovingRadical
