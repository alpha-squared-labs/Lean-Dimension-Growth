/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalFreeCurveRows
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayFrequencySupport
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScalarFibres

/-! At a vanishing generic output every retained direction has at most
q scales. A single translated scalar pays for one of the two normal
coordinates, before any cancellation on the plane. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay
variable {k : Type} [Field k] [Fintype k] {N r : ℕ}

theorem genericPair_planeBound [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    {F : Poly k (N+2)} (hom : F.IsHomogeneous 3) (P : Pencil k N)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (mask : Vec k 2 → Prop) (M : EndpointOpen k) (rank : ∀ t,M.test t → (P.matrix t).rank=r)
    (z : Vec k ((N+2)+(N+2))) (a : Vec k 2) :
    ‖genericPairTerm ψ F mask M.test (front z) (back z) a‖≤residueSize k^((N:ℝ)-r/2+2) := by
  let Q := residueSize k
  let ν := pairFrequency F (front z) (back z) a
  have pos : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  have cnt := card_le_univ (actualCentres P M (a 0+a 1) ν)
  have le : ((actualCentres P M (a 0+a 1) ν).card:ℝ)≤Q^2 := by
    change _≤(Fintype.card k:ℝ)^2
    exact_mod_cast (by simpa [Vec] using cnt : (actualCentres P M (a 0+a 1) ν).card≤(Fintype.card k)^2)
  apply (genericPairTerm_card ψ nt odd hom P model mask M rank _ _ a).trans
  apply (mul_le_mul_of_nonneg_right le (Real.rpow_nonneg pos.le _)).trans_eq
  rw [Real.rpow_add pos,Real.rpow_two,mul_comm]

theorem singleCurve_planeBound [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    {F : Poly k (N+2)} (hom : F.IsHomogeneous 3) (P : Pencil k N)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (mask : Vec k 2 → Prop) (M : EndpointOpen k) (rank : ∀ t,M.test t → (P.matrix t).rank=r)
    (z : Vec k ((N+2)+(N+2))) :
    ‖scalarPlaneAverage (singleCurveTerm P F ψ mask M z)‖≤residueSize k^((N:ℝ)-r/2+1) := by
  have pos : 0<residueSize k := Nat.cast_pos.mpr Fintype.card_pos
  apply singleCurve_average _ _ _ _ _ _ _ (Real.rpow_nonneg pos.le _)
  intro a _
  apply (genericPair_planeBound ψ nt odd hom P model mask M rank z a).trans_eq
  rw [show (N:ℝ)-r/2+2=1+((N:ℝ)-r/2+1) by ring,Real.rpow_add pos,Real.rpow_one]

theorem singleCurve_planeRows (N r : ℕ) (wide : 7≤N) (proper : r<N) (room : 13≤N+r) :
    ∃ d : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    (P : Pencil k N) (F : Poly k (N+2)),F.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (mask : Vec k 2 → Prop) (M : EndpointOpen k),(∀ t,M.test t → (P.matrix t).rank=r) →
    finrank k (curveFrequencySpace P M.test)+N≤2*r → ∀ (ψ : AddChar k ℂ),ψ≠1 → ringChar k≠2 →
    fitsFifth (fun z ↦ if front (n:=N+2) z=0 then 0 else scalarPlaneAverage (singleCurveTerm P F ψ mask M z)) 1 d := by
  have per (i : Fin N) := rayFrequencySupport N i (by omega)
  choose b chart using per
  let n := N+2
  let B := univ.sup b
  refine ⟨n+n+Fintype.card Bool*(n+n+max (n+n+1) B)+Fintype.card Bool,?_⟩
  intro k _ _ _ _ P F hom model mask M rank dim ψ nt odd
  let T := singleCurveTerm P F ψ mask M
  let V := curveFrequencySpace P M.test
  let i : Fin N := ⟨finrank k V,by change finrank k V+N≤2*r at dim;omega⟩
  obtain ⟨S,cx,cod,land⟩ := chart i k F hom V rfl
  let j := N-(i.val+1)
  have num : N+12≤3*r+j := by dsimp [j,i];change finrank k V+N≤2*r at dim;omega
  let β := (N:ℝ)-r/2+1
  have cost : 6*β-j≤5*(N:ℝ)-6 := by
    have v : (N:ℝ)+12≤3*r+j := by exact_mod_cast num
    dsimp [β];linarith
  apply supportedFifthRows N B j wide β 1 (by norm_num) cost (by dsimp [j];omega) S
    (cx.enlarge (le_sup (f:=b) (mem_univ i))) cod
  · intro z;split_ifs
    · rw [norm_zero,one_mul];exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    · rw [one_mul];exact singleCurve_planeBound ψ nt odd hom P model mask M rank z
  · intro z live
    have any : ∃ a,T z a≠0 := by
      by_contra! none
      apply live
      change (if _ then 0 else scalarPlaneAverage (T z))=0
      simp [scalarPlaneAverage,none]
    obtain ⟨a,ha⟩ := any
    have mem := (singleCurveTerm_live P F ψ mask M z a ha).2.2
    have hit := land (front z) (back z) (pairScale a) mem
    rwa [show Fin.append (front (n:=n) z) (back (m:=n) z)=z from Fin.append_castAdd_natAdd] at hit

theorem freeCurve_planeRows (N r : ℕ) (wide : 7≤N) (proper : r<N) (room : 18≤N+r+min (N-r) 2) :
    ∃ d : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],3≤Fintype.card k →
    ∀ (P : Pencil k N) (F : Poly k (N+2)),F.IsHomogeneous 3 → effective F=N+2 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (mask : Vec k 2 → Prop) (M : EndpointOpen k),(∀ t,M.test t → (P.matrix t).rank=r) →
    (∀ t,M.test t → eta P t=0) → ∀ (p q : Vec k 2),M.test p → M.test q → p 0*q 1-p 1*q 0≠0 →
    finrank k (curveFrequencySpace P M.test)+N≤2*r → ∀ (ψ : AddChar k ℂ),ψ≠1 → ringChar k≠2 →
    fitsFifth (fun z ↦ if front (n:=N+2) z=0 then 0 else scalarPlaneAverage (freeCurveTerm P F ψ mask M z)) 1 d := by
  obtain ⟨b,grid⟩ := curveFreeGrid N
  let n := N+2
  refine ⟨n+n+Fintype.card Bool*(n+n+max (n+n+1) b)+Fintype.card Bool,?_⟩
  intro k _ _ _ _ card P F hom full model mask M rank van p q hp hq apart dim ψ nt odd
  let V := curveFrequencySpace P M.test
  let j := N-finrank k V+min (N-r) 2
  have caps (t) (on : M.test t) : (N-r)+finrank k (rayFrequencySpace P t)≤N := by
    rw [rayFrequencySpace_finrank,ite_eq_left (show radicalRestriction (P.matrix t) (fun i ↦ eval t (P.b i))=0 from van t on),rank t on];omega
  obtain ⟨S,cx,cod,land⟩ := grid k card P F hom full model M.test p q hp hq apart (N-r) caps
  have num : N+18≤3*r+j := by change finrank k V+N≤2*r at dim;dsimp [j];omega
  let β := (N:ℝ)-r/2+2
  have cost : 6*β-j≤5*(N:ℝ)-6 := by
    have v : (N:ℝ)+18≤3*r+j := by exact_mod_cast num
    dsimp [β];linarith
  apply supportedFifthRows N b j wide β 1 (by norm_num) cost (by dsimp [j];omega) S cx cod
  · intro z;rw [one_mul];split_ifs
    · exact norm_zero.trans_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · apply average_norm_le
      have each (a) : ‖freeCurveTerm P F ψ mask M z a‖≤residueSize k^β := by
        unfold freeCurveTerm;split_ifs
        · exact genericPair_planeBound ψ nt odd hom P model mask M rank z a
        · exact norm_zero.trans_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      exact (sum_le_sum (fun a _ ↦ each a)).trans_eq (by simp [Vec,residueSize])
  · intro z live;split_ifs at live
    · exact (live rfl).elim
    · exact (freeCurve_live P F ψ mask M z live).elim (land z)

end DimensionGrowth.MovingRadical
