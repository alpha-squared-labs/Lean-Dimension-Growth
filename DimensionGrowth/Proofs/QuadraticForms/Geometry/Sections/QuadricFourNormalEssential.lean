/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourNormalFibres
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreEssential
import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.FourMovingShear
import Mathlib.Combinatorics.Nullstellensatz

/-! The full effective dimension of the original cubic forces the
linear normal outputs to fill the cokernel of its tangent quadratic form. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth.QuadricFourNormal
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] {n N : ℕ}

private theorem noPeriod (size : 3<Fintype.card k) {F : Poly k n} (hom : F.IsHomogeneous 3)
    (full : effective F=n) (u : Vec k n) (period : ∀ x,eval (x+u) F=eval x F) : u=0 := by
  have vanish : eval (0 : Vec k n) F=0 := by simpa using hom.eval_smul (0:k) (0 : Vec k n)
  have van : eval u F=0 := by simpa only [zero_add,vanish] using period 0
  have pol := cubicPolar_homogeneous hom u
  have zero : polar F u=0 := by
    apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ ↦ Finset.univ)
    · intro i
      exact ((degreeOf_le_totalDegree ..).trans pol.totalDegree_le).trans_lt (by simpa using (by omega : 2<Fintype.card k))
    · intro x _
      have plus := period x
      have neg := period (-x)
      rw [cubic_add_polars hom,van,add_zero] at plus neg
      have parity : eval (-x) (polar F u)=eval x (polar F u) := by
        simpa using pol.eval_smul (-1:k) x
      have linear : polar F (-x)= -polar F x := by
        change (Fintype.linearCombination k (fun i ↦ pderiv i F)) (-x)= -_
        exact map_neg _ _
      rw [parity,linear,map_neg] at neg
      apply (mul_eq_zero.mp (show (2:k)*eval x (polar F u)=0 by linear_combination plus+neg)).resolve_left (NeZero.ne _)
  let D := Fintype.linearCombination k (fun i ↦ pderiv i F)
  have rank : effective F+finrank k D.ker=n := (vertex_kernel_rank F).2
  exact (show u∈(⊥ : Submodule k (Vec k n)) from (show D.ker=⊥ from Submodule.finrank_eq_zero.mp (by omega)) ▸ (show u∈D.ker from zero))

theorem normalOutput_surjective (size : 3<Fintype.card k) {F : Poly k n} (hom : F.IsHomogeneous 3)
    (full : effective F=n) (L : Vec k n ≃ₗ[k] Vec k N × Vec k 4)
    (M : Mat k N) (sym : M.IsSymm) (B : Vec k 4 →ₗ[k] Vec k N) (C : Poly k 4)
    (model : ∀ x t,eval (L.symm (x,t)) F=t 0*quad M x+t 0*dot x (B t)+eval t C) :
    Function.Surjective (M.mulVecLin.range.mkQ.comp B) := by
  apply LinearMap.range_eq_top.mp
  rw [LinearMap.range_comp,Submodule.map_mkQ_eq_top]
  by_contra small
  obtain ⟨f,nf,kill⟩ := (M.mulVecLin.range ⊔ B.range).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr small)
  obtain ⟨c,hc⟩ := (dotProductEquiv k (Fin N)).surjective f
  have vanish (x : Vec k N) (hx : x∈M.mulVecLin.range ⊔ B.range) : c ⬝ᵥ x=0 := by
    change (dotProductEquiv k (Fin N) c) x=0
    rw [hc];exact kill hx
  have mc : M*ᵥ c=0 := by
    funext i
    have eq := vanish _ ((le_sup_left : M.mulVecLin.range≤M.mulVecLin.range ⊔ B.range) (LinearMap.mem_range_self M.mulVecLin (Pi.single i 1)))
    change c ⬝ᵥ M *ᵥ Pi.single i 1=0 at eq
    rw [sym.dotProduct_mulVec_comm] at eq
    simpa using eq
  let u := L.symm (c,0)
  have same (x : Vec k N) : quad M (x+c)=quad M x := by
    change (x+c) ⬝ᵥ M*ᵥ(x+c)=x ⬝ᵥ M*ᵥx
    rw [mulVec_add,mc,add_zero,add_dotProduct,sym.dotProduct_mulVec_comm (x:=c),mc,dotProduct_zero,add_zero]
  have period (z : Vec k n) : eval (z+u) F=eval z F := by
    obtain ⟨⟨x,t⟩,rfl⟩ := L.symm.surjective z
    rw [show L.symm (x,t)+u=L.symm (x+c,t) by rw [show u=L.symm (c,0) from rfl,←map_add];simp,model,model,same]
    change _+_ * ((x+c) ⬝ᵥ B t)+_=_+_ * (x ⬝ᵥ B t)+_
    rw [add_dotProduct,vanish _ ((le_sup_right : B.range≤M.mulVecLin.range ⊔ B.range) (LinearMap.mem_range_self B t)),add_zero]
  have stop := noPeriod size hom full u period
  have cz : c=0 := congrArg Prod.fst (show (c,(0 : Vec k 4))=0 from L.symm.injective (stop.trans (map_zero _).symm))
  exact nf (by rw [←hc,cz,map_zero])

end DimensionGrowth.QuadricFourNormal
