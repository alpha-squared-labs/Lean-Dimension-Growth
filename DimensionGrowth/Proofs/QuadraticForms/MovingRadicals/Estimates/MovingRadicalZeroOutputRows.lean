/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalPlaneCounts
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalPencilRankTests
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilMaximalSpace
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayGridSupport

/-! The vanishing-output plane outside the small ranks. The two independent
kernel spaces also give the sharper numerical constraint in residue
characteristic, using just their pairwise isotropy. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay RegularRadical MovingEightPair
variable {k : Type} [Field k] {N r : ℕ}

theorem residueMovingKernel_rank [NeZero (2:k)] (P : Pencil k N) (p q : Vec k 2)
    (apart : p 0*q 1-p 1*q 0≠0) (rp : (P.matrix p).rank=r) (rq : (P.matrix q).rank=r)
    (upper : ∀ t : Vec (Alg k) 2,(geometricMember P t).rank≤r) :
    2*(N-r-finrank k P.commonRadical)≤r := by
  let ι := algebraMap k (Alg k)
  let E := P.mapCoefficients ι
  let p' := extendVec ι p
  let q' := extendVec ι q
  have rank (t : Vec k 2) : (E.matrix (extendVec ι t)).rank=(P.matrix t).rank := by rw [matrix_map_direction,matrixRank_map]
  have top : ∀ t : Vec (Alg k) 2,(E.matrix t).rank≤(E.matrix p').rank := fun t ↦ (upper t).trans_eq ((rank p).trans rp).symm
  have det : p' 0*q' 1-p' 1*q' 0≠0 := (show _=ι (p 0*q 1-p 1*q 0) by rw [map_sub,map_mul,map_mul]) ▸ (map_ne_zero ι).mpr apart
  have same : (E.matrix p').rank=(E.matrix q').rank := ((rank p).trans rp).trans ((rank q).trans rq).symm
  let U := (E.matrix p').mulVecLin.ker
  let V := (E.matrix q').mulVecLin.ker
  let W := U⊔V
  have pair := E.maximalKernelPair p' q' det same top
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (2:k))⟩
  have iso := isotropicSpace_radical_dimension (E.matrix p') ((E.sym₀.smul _).add (E.sym₁.smul _)) W (pair.2 p')
  have split : W⊓(E.matrix p').mulVecLin.ker=U := inf_eq_right.mpr le_sup_left
  rw [split] at iso
  have du := (E.matrix p').mulVecLin.finrank_range_add_finrank_ker
  have dv := (E.matrix q').mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun,(rank p).trans rp] at du
  rw [finrank_range_mulVecLin,finrank_fin_fun,(rank q).trans rq] at dv
  change r+finrank (Alg k) U=N at du
  change r+finrank (Alg k) V=N at dv
  have dims := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [pair.1] at dims
  have d₀ := stacked_rank_add_radical P
  have d₁ := stacked_rank_add_radical E
  have maps : stacked E.M₀ E.M₁=(stacked P.M₀ P.M₁).map ι := (stacked_map _ _ ι).symm
  rw [maps,matrixRank_map] at d₁
  have equal : finrank (Alg k) E.commonRadical=finrank k P.commonRadical := Nat.add_left_cancel (d₁.trans d₀.symm)
  have arithmetic (n r u v w f : ℕ) (a : r+u=n) (b : r+v=n) (c : w+f=u+v) (d : 2*w≤n+u) : 2*(n-r-f)≤r := by omega
  apply arithmetic N r (finrank (Alg k) U) (finrank (Alg k) V) (finrank (Alg k) W) _ du dv _ iso
  rw [←equal];exact dims

theorem offCurve_planeRows (N r : ℕ) (seven : 7≤r) (size : N+6≤3*r) :
    ∃ (C : ℝ) (d : ℕ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (P : Pencil k N) (I : Fin r ↪ Fin N) (F : Poly k (N+2)),F.IsHomogeneous 3 →
      (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
      ∀ (mask : Vec k 2 → Prop) (M : EndpointOpen k),
      (∀ t,M.test t → (P.matrix t).rank=r ∧ ((P.matrix t).submatrix I I).det≠0) →
      (∀ t,M.test t → eta P t=0) → ∀ (ψ : AddChar k ℂ),ψ≠1 → ringChar k≠2 →
        fitsFifth (fun z ↦ if front (n:=N+2) z=0 then 0 else scalarPlaneAverage (offCurveTerm P F ψ mask M z)) C d := by
  let β := (N:ℝ)-r/2+1
  let A : ℝ := r+3
  have rr : (7:ℝ)≤r := by exact_mod_cast seven
  have small : (N:ℝ)+6≤3*r := by exact_mod_cast size
  have big : N+12≤3*r+(N-(r+2)) := by omega
  have hi : (N:ℝ)+12≤3*r+(N-(r+2):ℕ) := by exact_mod_cast big
  obtain ⟨C,d,nc,rows⟩ := projectedColumnRows N r β A (by dsimp [A];positivity) (by dsimp [β];linarith) (by dsimp [β];linarith)
  refine ⟨C,d,nc,?_⟩
  intro k _ _ _ _ P I F hom model mask M chart van ψ nt odd
  apply rows k P I F hom
  · intro z a nz
    unfold offCurveTerm at nz
    by_cases miss : pairFrequency F (front z) (back z) a∉curveFrequencySpace P M.test
    · rw [ite_eq_left miss] at nz
      have h := genericPairTerm_support ψ nt odd hom P model mask M.test (fun t ht ↦ (chart t ht).1)
        I (fun t ht ↦ (chart t ht).2) (front z) (back z) a nz
      rwa [show Fin.append (front (n:=N+2) z) (back (m:=N+2) z)=z from Fin.append_castAdd_natAdd] at h
    · exact (nz (ite_eq_right miss)).elim
  · intro z a
    have dead : ‖(0:ℂ)‖≤A*residueSize k^β := norm_zero.trans_le (mul_nonneg (by dsimp [A];positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    unfold offCurveTerm
    by_cases miss : pairFrequency F (front z) (back z) a∉curveFrequencySpace P M.test
    swap
    · rw [ite_eq_right miss];exact dead
    rw [ite_eq_left miss]
    by_cases yes : a 0*a 1*(a 0+a 1)≠0
    swap
    · rw [genericPairTerm,ite_eq_right yes];exact dead
    have cnt := (actualCentres_offCurve P I M chart (Or.inl van) _ miss _ (mul_ne_zero_iff.mp yes).2).1
    have le : ((actualCentres P M (a 0+a 1) (pairFrequency F (front z) (back z) a)).card:ℝ)≤A*residueSize k := by
      change _≤((r:ℝ)+3)*(Fintype.card k:ℝ);exact_mod_cast cnt
    apply (genericPairTerm_card ψ nt odd hom P model mask M (fun t ht ↦ (chart t ht).1) _ _ a).trans
    apply (mul_le_mul_of_nonneg_right le (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq
    rw [show β=((N:ℝ)-r/2)+1 from rfl,Real.rpow_add (show 0<residueSize k from Nat.cast_pos.mpr Fintype.card_pos),Real.rpow_one];unfold residueSize;ring

end DimensionGrowth.MovingRadical
