/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalMask
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRayPhysicalFamily
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRayPhysicalSupport
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularRadicalSystem
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPolynomialImageGrid

/-! A nonzero radical output cuts the actual affine normal centres.
The polynomial defining the moving cut uses the two original scalars,
so its degree and its endpoint mask remain uniform in the whole family. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.QuadricRadicalCut
open MaskedRay
variable {k : Type} [Field k]

private def sigma (k : Type) [Field k] : Poly k (12+10) := aVar (N:=8) k 0+aVar (N:=8) k 1
private def centre (k : Type) [Field k] (i : Fin 3) : Poly k (12+10) :=
  sigma k*xVar (N:=8) k (i.natAdd 7)+aVar (N:=8) k 1*hVar (N:=8) k (i.natAdd 7)
private def cut (Q : Poly k 3) : Poly k (12+10) := aeval (centre k) Q

private theorem eval_cut (Q : Poly k 3) (s : Vec k 2) (h x : Vec k 10) :
    eval (Fin.append (Fin.append s h) x) (cut Q)=
      eval ((s 0+s 1) • (back (m:=7) x:Vec k 3)+s 1 • (back (m:=7) h:Vec k 3)) Q := by
  change aeval (R:=k) _ (aeval (centre k) Q)=_
  rw [comp_aeval_apply,aeval_eq_eval]
  apply congrArg (fun t ↦ eval t Q)
  funext i
  simp [centre,sigma,xVar,aVar,hVar,back,-Fin.natAdd_eq_addNat]
  rfl

private def domain (Q : Poly k 3) (z : Vec (Alg k) 12) : Set (Vec (Alg k) 10) :=
  {x |
    eval (Fin.append z x) (geometric (cut Q))=0 ∧
    eval (Fin.append z x) (geometric (sigma k))≠0 ∧ eval (Fin.append z x) (geometric (maskPoly k 7))≠0}

private def family (F : Poly k 10) (Q : Poly k 3) : Twists k 12 10 10 :=
  { DimensionGrowth.physical (N:=7) F with domain := domain Q }

private theorem grid (F : Poly k 10) (Q : Poly k 3) (s : Vec k 2) (h x : Vec k 10) :
    geomGrid ((family F Q).domain (extendVec (algebraMap k (Alg k)) (Fin.append s h))) x ↔
      eval ((s 0+s 1) • (back (m:=7) x:Vec k 3)+s 1 • (back (m:=7) h:Vec k 3)) Q=0 ∧
      s 0+s 1≠0 ∧ (back (m:=7) x:Vec k 3) 0≠0 ∧ (back (m:=7) (x+h):Vec k 3) 0≠0 ∧
      quadricCentreCoefficient (back x) (back h) (s 0) (s 1)≠0 := by
  let η := algebraMap k (Alg k)
  have eq (D : Poly k (12+10)) : eval (Fin.append (extendVec η (Fin.append s h)) (extendVec η x)) (geometric D)=
      η (eval (Fin.append (Fin.append s h) x) D) := by rw [←mapAppend];exact (map_eval η _ D).symm
  change (_=0 ∧ _≠0 ∧ _≠0) ↔ _
  rw [eq,eq,eq,map_eq_zero_iff _ η.injective,map_ne_zero_iff _ η.injective,map_ne_zero_iff _ η.injective,eval_cut,maskEval]
  simp [sigma,aVar,-Fin.natAdd_eq_addNat,and_assoc]
  intros; rfl

private theorem size : ∃ b,∀ (k : Type) [Field k] (F : Poly k 10) (Q : Poly k 3),
    F.IsHomogeneous 3 → Q.IsHomogeneous 2 → (family F Q).size b := by
  obtain ⟨d,phys⟩ := physicalSize 7
  obtain ⟨b,result⟩ := polynomialTwists_size 12 10 10 (22+4+1) d
  refine ⟨b,?_⟩
  intro k _ F Q hom qh
  let η := algebraMap k (Alg k)
  let U : Chart (Alg k) (12+10) := ⟨[geometric (cut Q)],[geometric (sigma k),geometric (maskPoly k 7)]⟩
  have xd (i : Fin 10) : (xVar (N:=8) k i).totalDegree≤1 := by simp [xVar]
  have hd (i : Fin 10) : (hVar (N:=8) k i).totalDegree≤1 := by simp [hVar]
  have yd (i : Fin 10) : (xhVar (N:=8) k i).totalDegree≤1 := (totalDegree_add ..).trans (max_le (xd i) (hd i))
  have ad (i : Fin 2) : (aVar (N:=8) k i).totalDegree≤1 := by simp [aVar]
  have sd : (sigma k).totalDegree≤1 := (totalDegree_add ..).trans (max_le (ad 0) (ad 1))
  have centreDegree (i : Fin 3) : (centre k i).totalDegree≤2 := (totalDegree_add ..).trans (max_le
    ((totalDegree_mul ..).trans (Nat.add_le_add sd (xd _))) ((totalDegree_mul ..).trans (Nat.add_le_add (ad 1) (hd _))))
  have cq : (cut Q).totalDegree≤4 := (totalDegree_aeval_le (D:=2) Q (fun i _ ↦ centreDegree i)).trans
    (by nlinarith [qh.totalDegree_le])
  let i := (0 : Fin 3).natAdd 7
  have cm : (maskPoly k 7).totalDegree≤4 := (totalDegree_mul ..).trans (Nat.add_le_add
    ((totalDegree_mul ..).trans (Nat.add_le_add (xd i) (yd i)))
    ((totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans (Nat.add_le_add (ad 0) (xd i)))
      ((totalDegree_mul ..).trans (Nat.add_le_add (ad 1) (yd i))))))
  have deg (D : Poly k 22) (le : D.totalDegree≤4) : (geometric D).totalDegree≤4 := by
    simpa only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective] using le
  have eq : joint (family F Q).domain=U.carrier := by
    ext t
    change (eval (Fin.append (front (n:=10) t) (back (m:=12) t)) _=0 ∧ _≠0 ∧ _≠0) ↔ _
    rw [show Fin.append (front (n:=10) t) (back (m:=12) t)=t from Fin.append_castAdd_natAdd]
    simp [U,Chart.carrier,Fin.append_castAdd_natAdd]
  have old := phys k F hom
  refine result k (family F Q) rfl (eq ▸ Chart.complexity_carrier (b:=4) (U:=U) ⟨by simp [U],?_⟩) old.1 old.2.1 ?_
  · intro D mem
    rcases (by simpa [U] using mem : D=geometric (cut Q) ∨ D=geometric (sigma k) ∨ D=geometric (maskPoly k 7)) with rfl|rfl|rfl
    · exact deg _ cq
    · exact deg _ (sd.trans (by decide))
    · exact deg _ cm
  · intro σ z x
    have ev (D : Poly k 22) : eval (Fin.append (extendVec σ.toRingHom z) (extendVec σ.toRingHom x)) (geometric D)=
        σ (eval (Fin.append z x) (geometric D)) := by rw [←mapAppend,eval_geometric_conjugate]
    change (_=0 ∧ _≠0 ∧ _≠0) ↔ _
    rw [ev,ev,ev,map_eq_zero_iff _ σ.injective,map_ne_zero_iff _ σ.injective,map_ne_zero_iff _ σ.injective]
    rfl

private theorem finiteOutputs (F : Poly k 10) (Q : Poly k 3) : (family F Q).finiteFibres := by
  intro z w
  apply (Set.finite_singleton w).subset
  rintro x ⟨_,hx⟩
  have eq : (family F Q).D z x=x := by
    ext i;simp [Twists.D,family,physical,MaskedRay.physicalTwists,xVar,geometric,-Fin.natAdd_eq_addNat]
  exact eq ▸ hx

end DimensionGrowth.QuadricRadicalCut
