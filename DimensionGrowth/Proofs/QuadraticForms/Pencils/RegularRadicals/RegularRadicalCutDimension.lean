/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalCutFamily
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRayPhysicalSupport
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! On each live original scalar slice the affine translation of a
nonzero radical quadric defines a proper physical hypersurface. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.RegularRadicalCut
open MaskedRay
variable {k : Type} [Field k] {N : ℕ}

private theorem cut_map (Q : Poly k 3) : geometric (cut (N:=N) Q)=cut (N:=N) (geometric Q) := by
  let η := algebraMap k (Alg k)
  change map η (aeval (centre (N:=N) k) Q)=aeval _ _
  rw [map_aeval_eq_aeval_map_map]
  have eq : (fun i ↦ map η (centre (N:=N) k i))=centre (N:=N) (Alg k) := by
    funext i
    simp [centre,sigma,xVar,hVar,aVar]
  rw [eq]
  rfl

private theorem domainDimension (F : Poly k (N+3)) (Q : Poly k 3)
    (pos : ∃ t : Vec k 3,eval t Q≠0) (z : Vec (Alg k) (2+(N+3))) :
    dimAtMost ((family F Q).domain z) (N+2) := by
  let η := algebraMap k (Alg k)
  let s := front (n:=(N+3)) z
  let h := back (m:=2) (n:=(N+3)) z
  let p := back (m:=N) (n:=3) h
  let c := s 0+s 1
  have zEq : Fin.append s h=z := Fin.append_castAdd_natAdd
  have coeff (x : Vec (Alg k) (N+3)) : eval (Fin.append z x) (geometric (sigma (N:=N) k))=c := by
    rw [←zEq]
    simp [c,sigma,aVar,geometric,-Fin.natAdd_eq_addNat]
  by_cases nz : c=0
  · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx.2.1 ((coeff x).trans nz))
  let lift (i : Fin 3) : Poly (Alg k) (N+3) := C c*X (i.natAdd N)+C (s 1*p i)
  let D : Poly (Alg k) (N+3) := aeval lift (geometric Q)
  have ev (x : Vec (Alg k) (N+3)) : eval x D=eval (c • (back (m:=N) x:Vec (Alg k) 3)+s 1 • p) (geometric Q) := by
    change aeval (R:=Alg k) x (aeval lift (geometric Q))=_
    rw [comp_aeval_apply,aeval_eq_eval]
    apply congrArg (fun t ↦ eval t (geometric Q))
    funext i
    simp [lift,back]
  obtain ⟨t,hit⟩ := pos
  let q := extendVec η t
  let y := c⁻¹ • (q-s 1 • p)
  let x := Fin.append (0 : Vec (Alg k) N) y
  have tail : back (m:=N) x=y := funext (Fin.append_right (0 : Vec (Alg k) N) y)
  have witness : eval x D≠0 := by
    rw [ev,tail,show c • y+s 1 • p=q by simp [y,smul_smul,nz]]
    exact fun eq ↦ hit ((map_eq_zero_iff η η.injective).mp ((map_eval η t Q).trans eq))
  apply dimAtMost_subset _ (hypersurface_dimAtMost (show D≠0 from fun eq ↦ witness (eq ▸ map_zero _)))
  intro t mem
  have owns := mem.1
  change eval (Fin.append z t) (geometric (cut (N:=N) Q))=0 at owns
  rw [cut_map,←zEq,eval_cut] at owns
  exact (ev t).trans owns

end DimensionGrowth.RegularRadicalCut
