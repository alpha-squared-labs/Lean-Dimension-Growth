/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalCurveGrid
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilDisplacementHessianBlocks
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularTopQuadrics
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums
import TauCeti.Algebra.MvPolynomial.Units

/-! The two linear Laurent coefficients at independent directions give
two polar quadrics on the original displacement. Their tangential blocks
have rank at least three, and essentiality makes the polars independent. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil
variable {k : Type} [Field k] [Infinite k] [NeZero (2:k)] [NeZero (3:k)]

theorem denseDisplacement_dimension (P : Pencil k 7) {F : Poly k 9} (hom : F.IsHomogeneous 3)
    (full : effective F=9) (floor : P.minRank 3)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (s t : Vec k 2) (apart : s 0*t 1-s 1*t 0≠0) (a b : Vec k 7) :
    dimAtMost {h : Vec k 9 | eval h (polar F (Fin.append a s))=0 ∧ eval h (polar F (Fin.append b t))=0} 7 := by
  let R := splitEndpointCoordinates k 7 2
  have mod (z : Vec k 9) : eval z F=quad (P.matrix (R z).2) (R z).1+dot (fun i ↦ eval (R z).2 (P.b i)) (R z).1+eval (R z).2 P.C := by
    rw [←model,show Fin.append (R z).1 (R z).2=z from Fin.append_castAdd_natAdd]
  let U := Fin.append a s
  let V := Fin.append b t
  let A := polar F U
  let B := polar F V
  have irr (c : Vec k 7) (q : Vec k 2) (nz : q≠0) : Irreducible (polar F (Fin.append c q)) := by
    have tail : (R (Fin.append c q)).2=q := funext (Fin.append_right c q)
    have low := (P.displacementHessianBlocks hom R.toLinearMap R.surjective mod floor (Fin.append c q)).1
    change (P.matrix (R (Fin.append c q)).2).rank≤_ at low
    rw [tail] at low
    apply quadric_irreducible_of_effective (cubicPolar_homogeneous hom _)
    rw [←quadricHessian_rank_effective (cubicPolar_homogeneous hom _),show quadricHessian k 9 (polar F (Fin.append c q))=hessian F (Fin.append c q) from cubicHessianMap_apply hom _]
    exact (floor q nz).trans low
  have ia := irr a s (fun z ↦ apart (by simp [z]))
  have ib := irr b t (fun z ↦ apart (by simp [z]))
  let f := Fintype.linearCombination k (fun i ↦ pderiv i F)
  have inj : Function.Injective f := by
    have d := f.finrank_range_add_finrank_ker
    rw [Fintype.range_linearCombination,finrank_fin_fun,show finrank k (Submodule.span k (Set.range (fun i ↦ pderiv i F)))=9 from full] at d
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  have cop : ¬A∣B := by
    rintro ⟨c,fac⟩
    have unit := (ib.isUnit_or_isUnit fac).resolve_left ia.not_isUnit
    have constant := totalDegree_eq_zero_iff_eq_C.mp ((isUnit_iff_totalDegree_eq_zero unit.ne_zero).mp unit)
    have eq : B=c.coeff 0 • A := by rw [fac,smul_eq_C_mul,←constant,mul_comm]
    have call : f V=f ((c.coeff 0) • U) := by rw [map_smul];exact eq
    have read := congrArg (back (m:=7) (n:=2)) (inj call)
    have dep : t=(c.coeff 0) • s := by
      change back (m:=7) (n:=2) (Fin.append b t)=(c.coeff 0) • back (m:=7) (n:=2) (Fin.append a s) at read
      rwa [show back (m:=7) (n:=2) (Fin.append b t)=t from funext (Fin.append_right b t),
        show back (m:=7) (n:=2) (Fin.append a s)=s from funext (Fin.append_right a s)] at read
    apply apart
    rw [dep];change s 0*(c.coeff 0*s 1)-s 1*(c.coeff 0*s 0)=0;ring
  let S := {h : Vec k 9 | eval h A=0 ∧ eval h B=0}
  rcases S.eq_empty_or_nonempty with empty|live
  · exact Or.inl empty
  obtain ⟨d,dim,small⟩ := properIntersection_dimension A B ia cop S live (fun _ m ↦ m.1) (fun _ m ↦ m.2)
  exact Or.inr ⟨d,dim,by exact_mod_cast (show d≤7 by omega)⟩

end DimensionGrowth.MovingRadical
