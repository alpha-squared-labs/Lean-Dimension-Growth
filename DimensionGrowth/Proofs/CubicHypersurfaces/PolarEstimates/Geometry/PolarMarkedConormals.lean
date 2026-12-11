/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarSectionContact
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarFrequencyStrata
import all DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.LargeFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes

/-! Hyperplanes through a fixed point and tangent to the quadratic-cubic
intersection. The gradient plane gives two normal parameters on the
common zero locus of the two directional polars. Elsewhere a single
polynomial vector generates the normals annihilating the fixed point. -/

public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

private theorem largeFibre_dimension {m n s t : ℕ} [Infinite k] (Z : Set (Vec k (m+n)))
    (dim : dimAtMost Z (t+(s+1):ℕ)) : dimAtMost (largeFibreLocus Z s) t := by
  classical
  let j := (t+1)+(s+1)
  choose P nz van using fun a : Fin j → Fin (m+n) ↦ coordinate_equation_of_dimension Z dim (by dsimp [j];omega) a
  let D := Finset.univ.sup fun a ↦ (P a).totalDegree
  have rel : coordinateRelations Z j D := fun a ↦ ⟨P a,nz a,Finset.le_sup (f:=fun b ↦ (P b).totalDegree) (Finset.mem_univ a),van a⟩
  have fibre := largeFibre_relations Z (s:=s) (t:=t) rel
  apply dimAtMost_of_coordinate_equations
  intro a
  obtain ⟨H,hn,_,eq⟩ := fibre a
  exact ⟨H,hn,eq⟩

private def conormalPairMap (Q F : Poly k n) : Fin (n+n) → Poly k (n+2) :=
  Fin.append (fun i : Fin n ↦ X ((0:Fin 2).natAdd n)*rename (Fin.castAdd 2) (pderiv i Q) +
    X ((1:Fin 2).natAdd n)*rename (Fin.castAdd 2) (pderiv i F)) (fun i : Fin n ↦ X (i.castAdd 2))

private def conormalLineMap (Q F : Poly k n) (z : Vec k n) : Fin (n+n) → Poly k (n+1) :=
  Fin.append (fun i : Fin n ↦ X ((0:Fin 1).natAdd n) * rename (Fin.castAdd 1)
    (polar F z*pderiv i Q-polar Q z*pderiv i F)) (fun i : Fin n ↦ X (i.castAdd 1))

private theorem conormalPairMap_eval (Q F : Poly k n) (x : Vec k n) (a b : k) :
    (fun i ↦ eval (Fin.append x ![a,b]) (conormalPairMap Q F i)) =
      Fin.append (a • gradientAt Q x+b • gradientAt F x) x := by
  funext i
  cases i using Fin.addCases <;> simp [conormalPairMap,gradientAt,eval_rename,Function.comp_def,
    -Fin.natAdd_eq_addNat]

private theorem conormalLineMap_eval (Q F : Poly k n) (z x : Vec k n) (t : k) :
    (fun i ↦ eval (Fin.append x ![t]) (conormalLineMap Q F z i)) =
      Fin.append (t • (eval x (polar F z) • gradientAt Q x - eval x (polar Q z) • gradientAt F x)) x := by
  funext i
  cases i using Fin.addCases <;> simp [conormalLineMap,gradientAt,eval_rename,Function.comp_def,
    -Fin.natAdd_eq_addNat]

private theorem linearConstraint_line {A B a b : k} (relation : a*A+b*B=0) (active : ¬(A=0 ∧ B=0)) :
    ∃ t, t*B=a ∧ t*A=-b := by
  by_cases az : A=0
  · have bn : B≠0 := fun bz ↦ active ⟨az,bz⟩
    have z : b=0 := (mul_eq_zero.mp (by simpa [az] using relation)).resolve_right bn
    exact ⟨a/B,div_mul_cancel₀ a bn,by simp [az,z]⟩
  refine ⟨-b/A,?_,div_mul_cancel₀ _ az⟩
  field_simp
  linear_combination -relation

/-- Fix a nonzero projective point z and look only at frequency
hyperplanes containing it. If the two polar equations in direction z
cut the base dimension by at least one, positive-dimensional projective
contact occupies affine frequency dimension at most n-3. -/
theorem polarMarkedConormal_largeFibres [IsAlgClosed k] (Q F : Poly k n) (z : Vec k n) (width : 3≤n)
    (baseDim : dimAtMost {x | eval x Q=0 ∧ eval x F=0} (n-2:ℕ)) (sing : dimAtMost (singularCI ![Q,F]) 1)
    (excDim : dimAtMost {x | eval x Q=0 ∧ eval x F=0 ∧ eval x (polar Q z)=0 ∧ eval x (polar F z)=0} (n-3:ℕ)) :
    dimAtMost {v : Vec k n | eval z (linForm v)=0 ∧ ¬dimAtMost (polarFrequencySingular Q F v) 1} (n-3:ℕ) := by
  let X := {x | eval x Q=0 ∧ eval x F=0}
  let E := {x | eval x Q=0 ∧ eval x F=0 ∧ eval x (polar Q z)=0 ∧ eval x (polar F z)=0}
  let U := parametrizedImage E (conormalPairMap Q F)
  let V := parametrizedImage X (conormalLineMap Q F z)
  have du : dimAtMost U (n-1:ℕ) := dimAtMost_of_affineDim_le _ ((parametrizedImage_dimension E _).trans
    ((add_le_add_left (affineDim_le_of_dimAtMost excDim) 2).trans_eq (by exact_mod_cast (show n-3+2=n-1 by omega))))
  have dv : dimAtMost V (n-1:ℕ) := dimAtMost_of_affineDim_le _ ((parametrizedImage_dimension X _).trans
    ((add_le_add_left (affineDim_le_of_dimAtMost baseDim) 1).trans_eq (by exact_mod_cast (show n-2+1=n-1 by omega))))
  have cap := largeFibre_dimension (U∪V) (s:=1) (t:=n-3) (by rw [show n-3+(1+1)=n-1 by omega];exact dimAtMost_union du dv)
  apply dimAtMost_subset _ cap
  rintro v ⟨orth,big⟩ small
  apply big (dimAtMost_subset (T:=singularCI ![Q,F] ∪ {x | Fin.append v x∈U∪V}) _ (dimAtMost_union sing small))
  intro x on
  have qx : eval x Q=0 := on.1 0
  have fx : eval x F=0 := on.1 1
  by_cases rank : (jacobian ![Q,F] x).rank<2
  · exact Or.inl ⟨by simpa [Fin.forall_fin_succ] using And.intro qx fx,rank⟩
  obtain ⟨a,b,normal⟩ := polarSection_regularNormal Q F v x on.2 rank
  by_cases polarVan : eval x (polar Q z)=0 ∧ eval x (polar F z)=0
  · exact Or.inr (Or.inl ⟨x,⟨qx,fx,polarVan⟩,![a,b],(conormalPairMap_eval Q F x a b).trans (by rw [normal])⟩)
  have dotZero : z ⬝ᵥ v=0 := by
    change eval z (linForm v)=0 at orth
    simpa [linForm,dotProduct,mul_comm] using orth
  have relation : a*eval x (polar Q z)+b*eval x (polar F z)=0 := by
    rw [←normal,dotProduct_add,dotProduct_smul,dotProduct_smul] at dotZero
    simpa only [eval_polar_eq_dot_gradient,dot,smul_eq_mul,dotProduct] using dotZero
  obtain ⟨t,tb,ta⟩ := linearConstraint_line relation polarVan
  refine Or.inr (Or.inr ⟨x,⟨qx,fx⟩,![t],(conormalLineMap_eval Q F z x t).trans ?_⟩)
  rw [smul_sub,smul_smul,smul_smul,tb,ta,neg_smul,sub_neg_eq_add,normal]

end DimensionGrowth
