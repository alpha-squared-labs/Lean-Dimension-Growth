/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRayPhysicalFamily
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRayPhysicalSupport
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalZeroOutputRows
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScalarFibres
import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalEndpointDivisor
import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection

/-! Ordinary Fourier support applies to a scalar pair selected by a condition
on the original grid parameters. At rank six the bound from the finite set
of compatible directions reaches the required top physical degree. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay

theorem selectedPhysicalRowsOn (projection : Claim.projectScalarStrata) (N E L : ℕ) (positive : 0<L) (top : L≤2*(N+2))
    (K : ℝ) (nn : 0≤K)
    (low : 6*((L-1:ℕ)/2:ℝ)≤5*((N+2:ℕ):ℝ)-16)
    (high : 6*((L:ℝ)/2)-(L-(N+2):ℕ)≤5*((N+2:ℕ):ℝ)-16) :
    ∃ b C p : ℕ,∀ (k : Type) [Field k] [Fintype k],p<ringChar k →
    ∀ (F : Poly k (N+2)),F.IsHomogeneous 3 →
    ∀ (M V : EndpointOpen k) (H J : Submodule (Alg k) (Vec (Alg k) 2)) (O U : Set (Vec (Alg k) 2)),
    admissibleOpen H O E → admissibleOpen J U E →
    (∀ t,geomGrid O t ↔ M.test t) → (∀ t,geomGrid U t ↔ V.test t) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 →
    ∀ (T : Vec k ((N+2)+(N+2)) → Vec k 2 → ℂ),
      (∀ z a,T z a≠0 → T z a=genericPairTerm ψ F M.test V.test (front z) (back z) a) →
      (∀ z a,‖T z a‖≤K*residueSize k^((L:ℝ)/2)) →
      fitsFifth (fun z ↦ if front (n:=N+2) z=0 then 0 else scalarPlaneAverage (T z)) C b := by
  let n := N+2
  let β := (L:ℝ)/2
  let α := ((L-1:ℕ):ℝ)/2
  obtain ⟨s,sized⟩ := MaskedRay.physicalTwistsOn_size N E
  obtain ⟨B,p,W,fourier⟩ := physicalHighSupport n L s positive top
  let A := max K (W:ℝ)
  have na : 0≤A := nn.trans (le_max_left ..)
  obtain ⟨R,b,_,project⟩ := scalarPlaneAverage_fitsFifth projection n ((n+n)+2+B) (L-n) (by dsimp [n];omega)
    α β A na low high
  obtain ⟨C,hC⟩ := exists_nat_ge R
  refine ⟨b,C,p,?_⟩
  intro k _ _ large F hom M V H J O U adm admU grid gridU ψ nt T keep bound
  let X := MaskedRay.physicalTwistsOn F O U
  obtain ⟨S,cS,fibres,off⟩ := fourier k large (2+n) X ψ nt (sized k F H J O U hom adm admU)
    (MaskedRay.physicalTwistsOn_finiteFibres F O U)
  obtain ⟨joint,slices⟩ := MaskedRay.physicalScalarFibre_support (show L-n≤n by dsimp [n];omega) S cS fibres
  have one : 1≤residueSize k := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  have up {c : ℝ} (e : ℝ) (le : c≤A) := mul_le_mul_of_nonneg_right le (Real.rpow_nonneg (zero_le_one.trans one) e)
  have eps : β≤α+1 := by dsimp [β,α];rw [Nat.cast_sub positive];norm_num;linarith
  have each (z a) := (bound z a).trans (up β (le_max_left ..))
  have result := project k (MaskedRay.physicalScalarFibre S) T joint slices (fun z ↦ average_norm_le _ _
    ((sum_le_sum (fun a _ ↦ each z a)).trans_eq (by simp [Vec,residueSize]))) (fun z a ↦
    (each z a).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one eps) na)) (fun z a absent ↦ by
      by_cases empty : T z a=0
      · rw [empty,norm_zero];exact mul_nonneg na (Real.rpow_nonneg (zero_le_one.trans one) _)
      have eq := keep z a empty
      have yes : a 0*a 1*(a 0+a 1)≠0 := by
        intro gone;apply empty;rw [eq,genericPairTerm,ite_eq_right (not_ne_iff.mpr gone)]
      rw [eq,genericPairTerm,ite_eq_left yes]
      have tr := MaskedRay.physicalTraceOn F M V O U grid gridU ψ a (front z) (back z) (mul_ne_zero_iff.mp yes).2
      simp only [EndpointOpen.mask] at tr
      rw [←tr]
      exact (off _ (fun hit ↦ absent ((MaskedRay.physicalScalarFibre_grid S z a).mpr hit))).trans (up _ (le_max_right ..)))
  apply (result.monoConstant hC).of_norm_le
  intro z;split_ifs <;> simp

theorem selectedPhysicalRows (N E L : ℕ) (positive : 0<L) (top : L≤2*(N+2))
    (K : ℝ) (nn : 0≤K)
    (low : 6*((L-1:ℕ)/2:ℝ)≤5*((N+2:ℕ):ℝ)-16)
    (high : 6*((L:ℝ)/2)-(L-(N+2):ℕ)≤5*((N+2:ℕ):ℝ)-16) :
    ∃ b C p : ℕ,∀ (k : Type) [Field k] [Fintype k],p<ringChar k →
    ∀ (F : Poly k (N+2)),F.IsHomogeneous 3 →
    ∀ (d : ℕ) (D : Poly k 2) (pos : 0<d),d≤E → ∀ (form : D.IsHomogeneous d),D≠0 →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → let M := EndpointOpen.ofForm D form pos
    ∀ (T : Vec k ((N+2)+(N+2)) → Vec k 2 → ℂ),
      (∀ z a,T z a≠0 → T z a=genericPairTerm ψ F M.test M.test (front z) (back z) a) →
      (∀ z a,‖T z a‖≤K*residueSize k^((L:ℝ)/2)) →
      fitsFifth (fun z ↦ if front (n:=N+2) z=0 then 0 else scalarPlaneAverage (T z)) C b := by
  obtain ⟨b,C,p,rows⟩ := selectedPhysicalRowsOn projectScalarStrata N (2+E+1) L positive top K nn low high
  refine ⟨b,C,p,?_⟩
  intro k _ _ large F hom d D pos cap form nz ψ nt M T keep bound
  let O := {t | eval t (geometric D)≠0}
  have grid (t : Vec k 2) : geomGrid O t ↔ M.test t := by
    change eval ((algebraMap k (Alg k)) ∘ t) (MvPolynomial.map _ D)≠0 ↔ eval t D≠0
    rw [←MvPolynomial.map_eval,map_ne_zero_iff _ (algebraMap k (Alg k)).injective]
  obtain ⟨H,cx,V,mem,count,planes,defn,stable⟩ := polynomialOpen pos D form nz
  have adm : admissibleOpen H O (2+E+1) := ⟨cx.enlarge (by omega),V,mem,by omega,planes,defn,stable⟩
  exact rows k large F hom M M H H O O adm adm grid grid ψ nt T keep bound

theorem offCurveSixPhysicalRows (N E : ℕ) (wide : 7≤N) (narrow : N≤9) :
    ∃ b C p : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p<ringChar k → ringChar k≠2 →
    ∀ (P : Pencil k N) (I : Fin 6 ↪ Fin N) (F : Poly k (N+2)),F.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (d : ℕ) (D : Poly k 2) (pos : 0<d),d≤E → ∀ (form : D.IsHomogeneous d),D≠0 →
    let M := EndpointOpen.ofForm D form pos
    (∀ t,M.test t → (P.matrix t).rank=6 ∧ ((P.matrix t).submatrix I I).det≠0) →
    (∀ t,M.test t → eta P t=0) → ∀ (ψ : AddChar k ℂ),ψ≠1 →
      fitsFifth (fun z ↦ if front (n:=N+2) z=0 then 0 else scalarPlaneAverage (offCurveTerm P F ψ M.test M z)) C b := by
  let L := 2*N-4
  obtain ⟨b,C,p,rows⟩ := selectedPhysicalRows N E L (by dsimp [L];omega) (by dsimp [L];omega) 9 (by norm_num)
    (by dsimp [L];interval_cases N <;> norm_num) (by dsimp [L];interval_cases N <;> norm_num)
  refine ⟨b,C,p,?_⟩
  intro k _ _ _ _ large odd P I F hom model d D pos cap form nz M chart van ψ nt
  apply rows k large F hom d D pos cap form nz ψ nt
  · intro z a live
    by_cases miss : pairFrequency F (front z) (back z) a∉curveFrequencySpace P M.test
    · exact ite_eq_left miss
    · exact (live (ite_eq_right miss)).elim
  intro z a
  have dead : ‖(0:ℂ)‖≤9*residueSize k^((L:ℝ)/2) := norm_zero.trans_le (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  unfold offCurveTerm
  by_cases miss : pairFrequency F (front z) (back z) a∉curveFrequencySpace P M.test
  swap
  · rw [ite_eq_right miss];exact dead
  rw [ite_eq_left miss]
  by_cases yes : a 0*a 1*(a 0+a 1)≠0
  swap
  · rw [genericPairTerm,ite_eq_right yes];exact dead
  have cnt := (actualCentres_offCurve P I M chart (Or.inl van) _ miss _ (mul_ne_zero_iff.mp yes).2).1
  have le : ((actualCentres P M (a 0+a 1) (pairFrequency F (front z) (back z) a)).card:ℝ)≤9*residueSize k := by
    change _≤9*(Fintype.card k:ℝ);exact_mod_cast cnt
  apply (genericPairTerm_card ψ nt odd hom P model M.test M (fun t ht ↦ (chart t ht).1) _ _ a).trans
  apply (mul_le_mul_of_nonneg_right le (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq
  have exp : (L:ℝ)/2=(N:ℝ)-(6:ℕ)/2+1 := by dsimp [L];rw [Nat.cast_sub (show 4≤2*N by omega)];push_cast;ring
  rw [exp,Real.rpow_add (show 0<residueSize k from Nat.cast_pos.mpr Fintype.card_pos),Real.rpow_one];unfold residueSize;ring

end DimensionGrowth.MovingRadical
