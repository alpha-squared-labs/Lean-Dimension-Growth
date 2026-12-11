/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularCommonAmplitude
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightTangentBaseChange
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroLowRank
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.TwoOutputMoment

/-! Polynomial base change of the binary-output model in the nine-variable fourth-moment argument. -/
public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.NineRegular
variable {k : Type} [Field k]

private def binaryBlock (M : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3) : Poly k (6+3) :=
  X (Fin.natAdd 6 0)*rename (Fin.castAdd 3) (MovingEightPair.quadPoly M)+
    C 2*(∑ i,rename (fun j ↦ Fin.natAdd 6 j.succ) (B i)*X (Fin.castAdd 3 i))+rename (Fin.natAdd 6) c

private theorem binaryBlock_eval (M : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3) (x : Vec k 6) (t : Vec k 3) :
    eval (Fin.append x t) (binaryBlock M B c)=t 0*quad M x+2*dot (fun i ↦ eval ![t 1,t 2] (B i)) x+eval t c := by
  have tail : (fun i : Fin 2 ↦ t i.succ)=![t 1,t 2] := by funext i;fin_cases i <;> rfl
  simp only [binaryBlock,map_add,map_mul,map_sum,eval_X,eval_C,eval_rename,Function.comp_def,
    Fin.append_left,Fin.append_right,MovingEightPair.quadPoly_eval,tail]
  rfl

/-- The normalized equation and two independent outputs descend from the
given residue-field data at every geometric point. -/
theorem binaryBlock_geometricModel [Fintype k] (size : 3≤Fintype.card k)
    {F : Poly k (6+3)} (hom : F.IsHomogeneous 3) (M : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3)
    (hb : ∀ i,(B i).IsHomogeneous 2) (hc : c.IsHomogeneous 3)
    (rank : 2≤finrank k (Submodule.span k (Set.range B)))
    (model : ∀ x t,eval (Fin.append x t) F=t 0*quad M x+2*dot (fun i ↦ eval ![t 1,t 2] (B i)) x+eval t c) :
    let η := algebraMap k (Alg k)
    let G := fun i ↦ geometric (B i)
    2≤finrank (Alg k) (Submodule.span (Alg k) (Set.range G)) ∧
    ∀ x t,eval (Fin.append x t) (geometric F)=t 0*quad (M.map η) x+2*dot (fun i ↦ eval ![t 1,t 2] (G i)) x+eval t (geometric c) := by
  intro η G
  have cubic : (binaryBlock M B c).IsHomogeneous 3 :=
    (((isHomogeneous_X k _).mul (MovingEightPair.quadPoly_hom M).rename_isHomogeneous).add
      ((IsHomogeneous.sum _ _ _ fun i _ ↦ (hb i).rename_isHomogeneous.mul (isHomogeneous_X k _)).C_mul 2)).add hc.rename_isHomogeneous
  have eq : F=binaryBlock M B c := by
    apply hom.funext_of_le_card cubic _ (by rw [Cardinal.mk_fintype];exact_mod_cast size)
    intro z
    rw [←Fin.append_castAdd_natAdd (f:=z)]
    exact (model _ _).trans (binaryBlock_eval M B c (front (n:=3) z) (back (m:=6) z)).symm
  have columns := binaryMomentRows_extensionRank η B (binaryMomentRows_rank B hb rank)
  have cap := quadricZeroCentre_binaryColumn_rank G
  rw [finrank_range_mulVecLin] at cap
  refine ⟨columns.trans cap,?_⟩
  have mapped : geometric F=binaryBlock (M.map η) G (geometric c) := by
    simp [eq,binaryBlock,MovingEightPair.quadPoly,G,geometric,MvPolynomial.map_rename,η,map_ofNat]
  intro x t
  rw [mapped]
  exact binaryBlock_eval ..

end DimensionGrowth.NineRegular
