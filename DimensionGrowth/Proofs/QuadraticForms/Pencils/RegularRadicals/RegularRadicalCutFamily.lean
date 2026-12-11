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
namespace DimensionGrowth.RegularRadicalCut
open MaskedRay
variable {k : Type} [Field k] {N : ℕ}

private def sigma (k : Type) [Field k] : Poly k ((2+(N+3))+(N+3)) := aVar (N:=(N+1)) k 0+aVar (N:=(N+1)) k 1
private def centre (k : Type) [Field k] (i : Fin 3) : Poly k ((2+(N+3))+(N+3)) :=
  sigma (N:=N) k*xVar (N:=(N+1)) k (i.natAdd N)+aVar (N:=(N+1)) k 1*hVar (N:=(N+1)) k (i.natAdd N)
private def cut (Q : Poly k 3) : Poly k ((2+(N+3))+(N+3)) := aeval (centre (N:=N) k) Q

private theorem eval_cut (Q : Poly k 3) (s : Vec k 2) (h x : Vec k (N+3)) :
    eval (Fin.append (Fin.append s h) x) (cut (N:=N) Q)=
      eval ((s 0+s 1) • (back (m:=N) x:Vec k 3)+s 1 • (back (m:=N) h:Vec k 3)) Q := by
  change aeval (R:=k) _ (aeval (centre (N:=N) k) Q)=_
  rw [comp_aeval_apply,aeval_eq_eval]
  apply congrArg (fun t ↦ eval t Q)
  funext i
  simp [centre,sigma,xVar,aVar,hVar,back,-Fin.natAdd_eq_addNat]

private def domain (Q : Poly k 3) (z : Vec (Alg k) (2+(N+3))) : Set (Vec (Alg k) (N+3)) :=
  {x |
    eval (Fin.append z x) (geometric (cut (N:=N) Q))=0 ∧
    eval (Fin.append z x) (geometric (sigma (N:=N) k))≠0 ∧ eval (Fin.append z x) (geometric (maskPoly k N))≠0}

private def family (F : Poly k (N+3)) (Q : Poly k 3) : Twists k (2+(N+3)) (N+3) (N+3) :=
  { DimensionGrowth.physical (N:=N) F with domain := domain (N:=N) Q }

private theorem grid (F : Poly k (N+3)) (Q : Poly k 3) (s : Vec k 2) (h x : Vec k (N+3)) :
    geomGrid ((family F Q).domain (extendVec (algebraMap k (Alg k)) (Fin.append s h))) x ↔
      eval ((s 0+s 1) • (back (m:=N) x:Vec k 3)+s 1 • (back (m:=N) h:Vec k 3)) Q=0 ∧
      s 0+s 1≠0 ∧ (back (m:=N) x:Vec k 3) 0≠0 ∧ (back (m:=N) (x+h):Vec k 3) 0≠0 ∧
      quadricCentreCoefficient (back x) (back h) (s 0) (s 1)≠0 := by
  let η := algebraMap k (Alg k)
  have eq (D : Poly k ((2+(N+3))+(N+3))) : eval (Fin.append (extendVec η (Fin.append s h)) (extendVec η x)) (geometric D)=
      η (eval (Fin.append (Fin.append s h) x) D) := by rw [←mapAppend];exact (map_eval η _ D).symm
  change (_=0 ∧ _≠0 ∧ _≠0) ↔ _
  rw [eq,eq,eq,map_eq_zero_iff _ η.injective,map_ne_zero_iff _ η.injective,map_ne_zero_iff _ η.injective,eval_cut,maskEval]
  simp [sigma,aVar,-Fin.natAdd_eq_addNat,and_assoc]

private theorem size (N : ℕ) : ∃ b,∀ (k : Type) [Field k] (F : Poly k (N+3)) (Q : Poly k 3),
    F.IsHomogeneous 3 → Q.IsHomogeneous 2 → (family F Q).size b := by
  obtain ⟨d,phys⟩ := physicalSize N
  obtain ⟨b,result⟩ := polynomialTwists_size (2+(N+3)) (N+3) (N+3) (((2+(N+3))+(N+3))+4+1) d
  refine ⟨b,?_⟩
  intro k _ F Q hom qh
  let η := algebraMap k (Alg k)
  let U : Chart (Alg k) ((2+(N+3))+(N+3)) := ⟨[geometric (cut (N:=N) Q)],[geometric (sigma (N:=N) k),geometric (maskPoly k N)]⟩
  have xd (i : Fin (N+3)) : (xVar (N:=(N+1)) k i).totalDegree≤1 := by simp [xVar]
  have hd (i : Fin (N+3)) : (hVar (N:=(N+1)) k i).totalDegree≤1 := by simp [hVar]
  have yd (i : Fin (N+3)) : (xhVar (N:=(N+1)) k i).totalDegree≤1 := (totalDegree_add ..).trans (max_le (xd i) (hd i))
  have ad (i : Fin 2) : (aVar (N:=(N+1)) k i).totalDegree≤1 := by simp [aVar]
  have sd : (sigma (N:=N) k).totalDegree≤1 := (totalDegree_add ..).trans (max_le (ad 0) (ad 1))
  have centreDegree (i : Fin 3) : (centre (N:=N) k i).totalDegree≤2 := (totalDegree_add ..).trans (max_le
    ((totalDegree_mul ..).trans (Nat.add_le_add sd (xd _))) ((totalDegree_mul ..).trans (Nat.add_le_add (ad 1) (hd _))))
  have cq : (cut (N:=N) Q).totalDegree≤4 := (totalDegree_aeval_le (D:=2) Q (fun i _ ↦ centreDegree i)).trans
    (by nlinarith [qh.totalDegree_le])
  let i := (0 : Fin 3).natAdd N
  have cm : (maskPoly k N).totalDegree≤4 := (totalDegree_mul ..).trans (Nat.add_le_add
    ((totalDegree_mul ..).trans (Nat.add_le_add (xd i) (yd i)))
    ((totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans (Nat.add_le_add (ad 0) (xd i)))
      ((totalDegree_mul ..).trans (Nat.add_le_add (ad 1) (yd i))))))
  have deg (D : Poly k ((2+(N+3))+(N+3))) (le : D.totalDegree≤4) : (geometric D).totalDegree≤4 := by
    simpa only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective] using le
  have eq : joint (family F Q).domain=U.carrier := by
    ext t
    change (eval (Fin.append (front (n:=(N+3)) t) (back (m:=(2+(N+3))) t)) _=0 ∧ _≠0 ∧ _≠0) ↔ _
    rw [show Fin.append (front (n:=(N+3)) t) (back (m:=(2+(N+3))) t)=t from Fin.append_castAdd_natAdd]
    simp [U,Chart.carrier,Fin.append_castAdd_natAdd]
  have old := phys k F hom
  refine result k (family F Q) rfl (eq ▸ Chart.complexity_carrier (b:=4) (U:=U) ⟨by simp [U],?_⟩) old.1 old.2.1 ?_
  · intro D mem
    rcases (by simpa [U] using mem : D=geometric (cut (N:=N) Q) ∨ D=geometric (sigma (N:=N) k) ∨ D=geometric (maskPoly k N)) with rfl|rfl|rfl
    · exact deg _ cq
    · exact deg _ (sd.trans (by decide))
    · exact deg _ cm
  · intro σ z x
    have ev (D : Poly k ((2+(N+3))+(N+3))) : eval (Fin.append (extendVec σ.toRingHom z) (extendVec σ.toRingHom x)) (geometric D)=
        σ (eval (Fin.append z x) (geometric D)) := by rw [←mapAppend,eval_geometric_conjugate]
    change (_=0 ∧ _≠0 ∧ _≠0) ↔ _
    rw [ev,ev,ev,map_eq_zero_iff _ σ.injective,map_ne_zero_iff _ σ.injective,map_ne_zero_iff _ σ.injective]
    rfl

private theorem finiteOutputs (F : Poly k (N+3)) (Q : Poly k 3) : (family F Q).finiteFibres := by
  intro z w
  apply (Set.finite_singleton w).subset
  rintro x ⟨_,hx⟩
  have eq : (family F Q).D z x=x := by
    ext i;simp [Twists.D,family,physical,MaskedRay.physicalTwists,xVar,geometric,-Fin.natAdd_eq_addNat]
  exact eq ▸ hx

end DimensionGrowth.RegularRadicalCut
