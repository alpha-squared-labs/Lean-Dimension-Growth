/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalSingleCurveRows
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalCurveGrid
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalOffCurveRows
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScalarFibres

/-! For a free translated scalar, both the original tangent frequency
and the original tangent gradient lie in the all-directions intersection.
The direct curve count gives the full fifth-scale row as soon as its
codimension suffices without a cut in the normal frequencies. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay
variable {k : Type} [Field k] [Fintype k] {N r : ℕ}

@[expose] def freeCurveTerm (P : Pencil k N) (F : Poly k (N+2)) (ψ : AddChar k ℂ)
    (mask : Vec k 2 → Prop) (M : EndpointOpen k) (z : Vec k ((N+2)+(N+2))) (a : Vec k 2) : ℂ :=
  if front (n:=2) (gradientAt F (front (n:=N+2) z))∈curveFrequencySpace P M.test ∧
      pairFrequency F (front z) (back z) a∈curveFrequencySpace P M.test then
    genericPairTerm ψ F mask M.test (front z) (back z) a else 0

theorem freeCurve_live (P : Pencil k N) (F : Poly k (N+2)) (ψ : AddChar k ℂ)
    (mask : Vec k 2 → Prop) (M : EndpointOpen k) (z : Vec k ((N+2)+(N+2)))
    (nz : scalarPlaneAverage (freeCurveTerm P F ψ mask M z)≠0) :
    front (n:=2) (gradientAt F (front (n:=N+2) z))∈curveFrequencySpace P M.test ∧
      front (m:=N) (n:=2) (back (m:=N+2) z)∈curveFrequencySpace P M.test := by
  let W := curveFrequencySpace P M.test
  have any : ∃ a,freeCurveTerm P F ψ mask M z a≠0 := by
    by_contra! none
    exact nz (by simp [scalarPlaneAverage,none])
  obtain ⟨a,ha⟩ := any
  unfold freeCurveTerm at ha
  split_ifs at ha with hit
  · refine ⟨hit.1,?_⟩
    have v := W.sub_mem hit.2 (W.smul_mem (pairScale a) hit.1)
    change front (n:=2) (back (m:=N+2) z)+pairScale a • front (n:=2) (gradientAt F (front (n:=N+2) z))-pairScale a • front (n:=2) (gradientAt F (front (n:=N+2) z))∈W at v
    simpa only [add_sub_cancel_right] using v
  · exact (ha rfl).elim

theorem splitCurveTerms (P : Pencil k N) (F : Poly k (N+2)) (ψ : AddChar k ℂ)
    (mask : Vec k 2 → Prop) (M : EndpointOpen k) (z : Vec k ((N+2)+(N+2))) :
    genericPart ψ F mask M.test (front z) (back z)=
    scalarPlaneAverage (offCurveTerm P F ψ mask M z)+scalarPlaneAverage (singleCurveTerm P F ψ mask M z)+
      scalarPlaneAverage (freeCurveTerm P F ψ mask M z) := by
  rw [genericPart_eq_average]
  unfold scalarPlaneAverage
  rw [←mul_add,←mul_add,←sum_add_distrib,←sum_add_distrib]
  apply congrArg (_*·); apply sum_congr rfl
  intro a _
  by_cases inside : pairFrequency F (front z) (back z) a∈curveFrequencySpace P M.test <;>
    by_cases grad : front (n:=2) (gradientAt F (front (n:=N+2) z))∈curveFrequencySpace P M.test <;>
    simp [offCurveTerm,singleCurveTerm,freeCurveTerm,inside,grad]

theorem genericPair_activeBound [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    {F : Poly k (N+2)} (hom : F.IsHomogeneous 3) (P : Pencil k N)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (mask : Vec k 2 → Prop) (M : EndpointOpen k) (rank : ∀ t,M.test t → (P.matrix t).rank=r)
    (active : ∀ t,M.test t → eta P t≠0) (z : Vec k ((N+2)+(N+2))) (a : Vec k 2) :
    ‖genericPairTerm ψ F mask M.test (front z) (back z) a‖≤4*residueSize k^((N:ℝ)-r/2+1) := by
  let Q := residueSize k
  let B := Q^((N:ℝ)-r/2)
  let A := 4*Q^((N:ℝ)-r/2+1)
  have pos : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  have one : 1≤Q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  have nn : 0≤B := Real.rpow_nonneg pos.le _
  have na : 0≤A := mul_nonneg (by norm_num) (Real.rpow_nonneg pos.le _)
  by_cases yes : a 0*a 1*(a 0+a 1)≠0
  swap
  · rw [genericPairTerm,ite_eq_right yes];exact norm_zero.trans_le na
  have size := actualCentres_active P M _ (mul_ne_zero_iff.mp yes).2 (pairFrequency F (front z) (back z) a) active
  have lim : ((actualCentres P M (a 0+a 1) (pairFrequency F (front z) (back z) a)).card:ℝ) ≤ (Q+1)*2 := by
    change _≤((Fintype.card k:ℝ)+1)*2;exact_mod_cast size
  apply (genericPairTerm_card ψ nt odd hom P model mask M rank _ _ a).trans
  apply (mul_le_mul_of_nonneg_right (lim.trans (by linarith : (Q+1)*2≤4*Q)) nn).trans_eq
  dsimp only [A,B]
  rw [Real.rpow_add pos,Real.rpow_one];ring

theorem freeCurve_activeBound [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    {F : Poly k (N+2)} (hom : F.IsHomogeneous 3) (P : Pencil k N)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (mask : Vec k 2 → Prop) (M : EndpointOpen k) (rank : ∀ t,M.test t → (P.matrix t).rank=r)
    (active : ∀ t,M.test t → eta P t≠0) (z : Vec k ((N+2)+(N+2))) :
    ‖scalarPlaneAverage (freeCurveTerm P F ψ mask M z)‖≤4*residueSize k^((N:ℝ)-r/2+1) := by

  let A := 4*residueSize k^((N:ℝ)-r/2+1)
  have each (a) : ‖freeCurveTerm P F ψ mask M z a‖≤A := by
    unfold freeCurveTerm;split_ifs
    · exact genericPair_activeBound ψ nt odd hom P model mask M rank active z a
    · exact norm_zero.trans_le (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  apply average_norm_le
  exact (sum_le_sum (fun a _ ↦ each a)).trans_eq (by simp [A,Vec,residueSize])

theorem freeCurve_activeRows (N r : ℕ) (wide : 7≤N) (proper : r<N)
    (room : 14≤N+r+min (N-(r+1)) 2) :
    ∃ d : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],3≤Fintype.card k →
      ∀ (P : Pencil k N) (F : Poly k (N+2)),F.IsHomogeneous 3 → effective F=N+2 →
      (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
      ∀ (mask : Vec k 2 → Prop) (M : EndpointOpen k),
      (∀ t,M.test t → (P.matrix t).rank=r) → (∀ t,M.test t → eta P t≠0) →
      ∀ (p q : Vec k 2),M.test p → M.test q → p 0*q 1-p 1*q 0≠0 →
      finrank k (curveFrequencySpace P M.test)+N≤2*(r+1) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ringChar k≠2 →
        fitsFifth (fun z ↦ if front (n:=N+2) z=0 then 0 else scalarPlaneAverage (freeCurveTerm P F ψ mask M z)) 4 d := by
  obtain ⟨b,grid⟩ := curveFreeGrid N
  let n := N+2
  let e := N-(r+1)
  let s := min e 2
  let β := (N:ℝ)-r/2+1
  refine ⟨n+n+Fintype.card Bool*(n+n+max (n+n+1) b)+Fintype.card Bool,?_⟩
  intro k _ _ _ _ card P F hom full model mask M rank active p q hp hq apart dim ψ nt odd
  let V := curveFrequencySpace P M.test
  let j := N-finrank k V+s
  have dV : finrank k V≤N := by simpa using V.finrank_le
  have caps (t) (on : M.test t) : e+finrank k (rayFrequencySpace P t)≤N := by
    rw [rayFrequencySpace_finrank,ite_eq_right (show radicalRestriction (P.matrix t) (fun i ↦ eval t (P.b i))≠0 from active t on),rank t on];dsimp [e];omega
  obtain ⟨S,cx,cod,land⟩ := grid k card P F hom full model M.test p q hp hq apart e caps
  have req : N+12≤3*r+j := by
    change finrank k V+N≤2*(r+1) at dim
    dsimp [j,s,e];omega
  have cost : 6*β-j≤5*(N:ℝ)-6 := by
    have cast : (N:ℝ)+12≤3*r+j := by exact_mod_cast req
    dsimp [β];linarith
  apply supportedFifthRows N b j wide β 4 (by norm_num) cost (by dsimp [j,s,e];omega) S cx cod
  · intro z;split_ifs
    · exact norm_zero.trans_le (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    · exact freeCurve_activeBound ψ nt odd hom P model mask M rank active z
  · intro z live
    split_ifs at live
    · exact (live rfl).elim
    · exact (freeCurve_live P F ψ mask M z live).elim (land z)

end DimensionGrowth.MovingRadical
