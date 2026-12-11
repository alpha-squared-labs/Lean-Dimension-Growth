/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreLinearShift
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ShiftProperIntersection
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Algebra.MvPolynomial.Degrees

/-! The split cubic's full effective dimension excludes a common
tangential radical direction. Agreement of a cubic on a finite grid
of side greater than three suffices to identify the translated
polynomials before passing to the algebraic closure. -/

public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] {N : ℕ}

theorem quadricZeroCentre_tangentEssential_of_effective (q : 3 < Fintype.card k)
    (F : Poly k (N+3)) (cubic : F.IsHomogeneous 3) (full : effective F=N+3)
    (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3) (C₀ : Vec k 3 → k)
    (model : ∀ x t, eval (Fin.append x t) F = quadricZeroCentreModel M B C₀ x t) :
    quadricZeroCentreTangentEssential M B := by
  classical
  intro c radical van
  let h := Fin.append c (0 : Vec k 3)
  have translate (z : Vec k (N+3)) : eval (z+h) F=eval z F := by
    let x := z ∘ Fin.castAdd 3
    let t := z ∘ Fin.natAdd N
    have split : Fin.append x t=z := Fin.append_castAdd_natAdd
    have sum : z+h = Fin.append (x+c) t := by
      rw [←split]
      funext i
      cases i using Fin.addCases <;> simp [h,-Fin.natAdd_eq_addNat]
    have same : quad M (x+c)=quad M x := by
      change (x+c) ⬝ᵥ M *ᵥ (x+c)=x ⬝ᵥ M *ᵥ x
      rw [mulVec_add,radical,add_zero,add_dotProduct,sym.dotProduct_mulVec_comm (x:=c) (y:=x),radical,dotProduct_zero,add_zero]
    rw [sum,←split,model,model]
    change t 0*quad M (x+c)+quadricZeroCentreOutputs B t ⬝ᵥ (x+c)+C₀ t =
      t 0*quad M x+quadricZeroCentreOutputs B t ⬝ᵥ x+C₀ t
    rw [same,dotProduct_add,dotProduct_comm (quadricZeroCentreOutputs B t) c,show c ⬝ᵥ _ = 0 from van t,add_zero]
  have deg : (affineTranslate h F-F).totalDegree ≤ 3 := by
    apply (totalDegree_sub ..).trans (max_le _ cubic.totalDegree_le)
    exact ((totalDegree_aeval_le (D := 1) F (fun i _ ↦ (totalDegree_add ..).trans
      (max_le (TauCeti.totalDegree_X_le _) (by simp)))).trans_eq (mul_one _)).trans cubic.totalDegree_le
  have equation : affineTranslate h F = F := by
    apply sub_eq_zero.mp
    apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ ↦ Finset.univ)
    · intro i
      exact ((degreeOf_le_totalDegree _ _).trans deg).trans_lt (by simpa using q)
    · intro z _
      rw [map_sub,affineTranslate_eval,translate,sub_self]
  let ι := algebraMap k (Alg k)
  let G := geometric F
  let u := ι ∘ h
  have same : affineTranslate u G=G := (affineTranslate_map ι h F).symm.trans (congrArg (MvPolynomial.map ι) equation)
  have homG : G.IsHomogeneous 3 := cubic.map ι
  have zero : polar G u=0 := MvPolynomial.funext fun x ↦
    (translationOnSubspace_polar homG ⊤ u (fun z _ ↦ (affineTranslate_eval u z G).symm.trans (congrArg (eval z) same)) x
      Submodule.mem_top).trans (map_zero _).symm
  let D := Fintype.linearCombination (Alg k) (fun i ↦ pderiv i G)
  have dims : effective G+finrank (Alg k) D.ker=N+3 := (vertex_kernel_rank G).2
  have eff : effective G=N+3 := (effective_baseChange (E := Alg k) F).trans full
  have trivial : D.ker=⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have mem : u ∈ D.ker := zero
  have uz : u=0 := (show u ∈ (⊥ : Submodule (Alg k) _) from trivial ▸ mem)
  funext i
  have value : ι (c i)=0 := by simpa [u,h] using congrFun uz (i.castAdd 3)
  exact (map_eq_zero ι).mp value

end DimensionGrowth
