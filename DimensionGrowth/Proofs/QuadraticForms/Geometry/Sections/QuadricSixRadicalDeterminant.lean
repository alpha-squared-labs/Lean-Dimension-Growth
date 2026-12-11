/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFiveRadicalSupport
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! Six independent radical outputs identify the ternary quadratic
system with all symmetric entries. Every compatible tangential frequency
is the sum of two rank-one matrices and lies on one proper cubic. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem quadricSixRadical_frequencyDeterminant {k : Type} [Field k] [NeZero (2:k)] {N : ℕ}
    (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3) (bh : ∀i,(B i).IsHomogeneous 2)
    (ess : quadricZeroCentreTangentEssential M B) (six : M.rank+6≤N) :
    let n := N+3
    ∃ P : Poly k (n+n),P.totalDegree≤3 ∧ P≠0 ∧ ∀ (d v : Vec k N) (p η t : Vec k 3) (b r : k),
      b+r≠0 → quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range →
      eval (Fin.append (Fin.append d p) (Fin.append v η)) P=0 := by
  intro n
  let H := homogeneousSubmodule (Fin 3) k 2
  have size : finrank k H=6 := by
    rw [show H=homogeneousSubmodule (Fin 3) k 2 from rfl,TauCeti.finrank_homogeneousSubmodule_eq_multichoose,
      Fintype.card_fin,Nat.multichoose_eq]
    decide
  have rk := quadricRadicalOutput_finrank M B ess
  have range : (quadricRadicalOutputMap M B).range=H := Submodule.eq_of_le_of_finrank_le
    (show (quadricRadicalOutputMap M B).range≤H from quadricRadicalOutput_homogeneous M B bh) (size.le.trans (by omega))
  have existsCoeff (i j : Fin 3) : ∃ c : M.mulVecLin.ker,quadricRadicalOutputMap M B c=X i*X j := by
    change X i*X j∈(quadricRadicalOutputMap M B).range
    rw [range]
    exact (isHomogeneous_X k i).mul (isHomogeneous_X k j)
  choose c hc using existsCoeff
  let freq : Vec k (n+n) →ₗ[k] Vec k N := LinearMap.pi fun i : Fin N ↦ LinearMap.proj ((i.castAdd 3).natAdd n)
  let entry (i j : Fin 3) := (dotProductEquiv k (Fin N) (c i j).val).comp freq
  let matrix : Mat (Poly k (n+n)) 3 := of fun i j ↦ functionalPolynomial (entry i j)
  let P := matrix.det
  have form (d v : Vec k N) (p η : Vec k 3) :
      eval (Fin.append (Fin.append d p) (Fin.append v η)) P=(of fun i j ↦ (c i j).val ⬝ᵥ v).det := by
    rw [show P=matrix.det from rfl,RingHom.map_det]
    congr 1
    ext i j
    change eval _ (functionalPolynomial (entry i j))=(c i j).val ⬝ᵥ v
    rw [eval_functionalPolynomial]
    change (c i j).val ⬝ᵥ (freq (Fin.append (Fin.append d p) (Fin.append v η)))=_
    congr 1
    funext h
    change Fin.append _ _ _=_
    rw [Fin.append_right,Fin.append_left]
  have test (i j : Fin 3) (t : Vec k 3) :
      (c i j).val ⬝ᵥ quadricZeroCentreOutputs B t=t i*t j := by
    rw [←quadricRadicalOutput_eval,hc,map_mul,eval_X,eval_X]
  have nz : P≠0 := by
    let v := ∑ i : Fin 3,quadricZeroCentreOutputs B (Pi.single i 1)
    have id : (of fun i j ↦ (c i j).val ⬝ᵥ v)=1 := by
      ext i j
      change (c i j).val ⬝ᵥ (∑ h : Fin 3,quadricZeroCentreOutputs B (Pi.single h 1))=_
      rw [dotProduct_sum]
      simp only [test]
      fin_cases i <;> fin_cases j <;> simp [Pi.single_apply]
    intro zero
    have e := form 0 v 0 0
    rw [zero,map_zero,id,det_one] at e
    exact zero_ne_one e
  refine ⟨P,(totalDegree_det_le (d:=1) (fun i j ↦ (functionalPolynomial_hom (entry i j)).totalDegree_le)).trans (by decide),nz,?_⟩
  intro d v p η t b r den hit
  let z := t+(r/(b+r)) • p
  have values (i j : Fin 3) : (c i j).val ⬝ᵥ v= -((b+r)*z i*z j)-(b*r/(b+r))*p i*p j := by
    have eq := quadricRegularRadical_compatibility M sym B bh d v p t b r den hit (c i j)
    dsimp only at eq
    rw [hc,map_mul,map_mul,eval_X,eval_X,eval_X,eval_X] at eq
    change (c i j).val ⬝ᵥ v + (b+r)*(z i*z j)+(b*r/(b+r))*(p i*p j)=0 at eq
    linear_combination eq
  rw [form,Matrix.det_fin_three]
  simp only [Matrix.of_apply,values]
  ring

end DimensionGrowth
