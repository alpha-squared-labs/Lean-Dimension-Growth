/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalPhysicalTrace
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRankSixRows
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScalarFibres
import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalEndpointDivisor

/-! The width-seven, rank-six active chart admits the physical nine-frequency
argument. The actual moving radical costs at most two scales per direction;
the nine-dimensional ordinary Fourier support gives the final normal gain. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay RegularRadical

theorem rankSixActiveRows (E : ℕ) : ∃ b C p : ℕ,∀ (k : Type) [Field k] [Fintype k]
    [NeZero (2:k)] [NeZero (3:k)],p<ringChar k → ringChar k≠2 →
    ∀ (P : Pencil k 7) (F : Poly k 9),F.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (d : ℕ) (D : Poly k 2),0<d → d≤E → D.IsHomogeneous d → D≠0 →
    (∀ t,eval t D≠0 → (P.matrix t).rank=6) → (∀ t,eval t D≠0 → eta P t≠0) →
    ∀ ψ : AddChar k ℂ,ψ≠1 → fitsFifth (fun z : Vec k (9+9) ↦ if front z=0 then 0 else
      genericPart ψ F (fun t ↦ eval t D≠0) (fun t ↦ eval t D≠0) (front z) (back z)) C b := by
  obtain ⟨s,sized⟩ := physicalTwists_size (2+E+1)
  obtain ⟨B,p,T,fourier⟩ := nineFrequencySupport s
  let A := max 4 (T:ℝ)
  have nn : 0≤A := (by norm_num : (0:ℝ)≤4).trans (le_max_left ..)
  obtain ⟨R,b,_,project⟩ := scalarPlaneAverage_fitsFifth projectScalarStrata 9 (20+B) 1 (by decide)
    (9/2) 5 A nn (by norm_num) (by norm_num)
  obtain ⟨C,hC⟩ := exists_nat_ge R
  refine ⟨b,C,p,?_⟩
  intro k _ _ _ _ large odd P F hom model d D pos cap form nz rank active ψ nt
  let O := {t | eval t (geometric D)≠0}
  let M := EndpointOpen.ofForm D form pos
  have grid (t : Vec k 2) : geomGrid O t ↔ M.test t := by
    change eval ((algebraMap k (Alg k)) ∘ t) (MvPolynomial.map _ D)≠0 ↔ eval t D≠0
    rw [←MvPolynomial.map_eval,map_ne_zero_iff _ (algebraMap k (Alg k)).injective]
  obtain ⟨H,cx,V,mem,count,planes,defn,stable⟩ := polynomialOpen pos D form nz
  have adm : admissibleOpen H O (2+E+1) := ⟨cx.enlarge (by omega),V,mem,by omega,planes,defn,stable⟩
  let X := physicalTwists F O
  obtain ⟨S,cS,fibres,off⟩ := fourier k large 11 X ψ nt (sized k F H O hom adm) (physicalTwists_finiteFibres F O)
  obtain ⟨joint,slices⟩ := physicalScalarFibre_support S cS fibres
  let G (z : Vec k (9+9)) := genericPairTerm ψ F M.test M.test (front z) (back z)
  have one : 1≤residueSize k := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  have posq := zero_le_one.trans one
  have up {c : ℝ} (e : ℝ) (le : c≤A) := mul_le_mul_of_nonneg_right le (Real.rpow_nonneg posq e)
  have each (z a) : ‖G z a‖≤A*residueSize k^(5:ℝ) := by
    have lim := genericPair_activeBound ψ nt odd hom P model M.test M rank active z a
    norm_num only [Nat.cast_ofNat,show (7:ℝ)-6/2+1=5 by norm_num] at lim
    exact lim.trans (up 5 (le_max_left ..))
  have bound := project k (physicalScalarFibre S) G joint slices (fun z ↦ average_norm_le _ _
    ((sum_le_sum (fun a _ ↦ each z a)).trans_eq (by simp [Vec,residueSize])))
    (fun z a ↦ (each z a).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (by norm_num)) nn))
    (fun z a absent ↦ by
      by_cases yes : a 0*a 1*(a 0+a 1)≠0
      swap
      · rw [show G z a=0 from ite_eq_right yes,norm_zero];exact mul_nonneg nn (Real.rpow_nonneg posq _)
      have tr := physicalTrace F M O grid ψ a (front z) (back z) (mul_ne_zero_iff.mp yes).2
      rw [show G z a=_ from ite_eq_left yes]
      simp only [EndpointOpen.mask] at tr
      rw [←tr]
      exact (off _ (fun hit ↦ absent ((physicalScalarFibre_grid S z a).mpr hit))).trans (up _ (le_max_right ..)))
  apply (bound.monoConstant hC).of_norm_le
  intro z
  change ‖if _ then _ else genericPart ψ F M.test M.test _ _‖≤_
  rw [genericPart_eq_average];split_ifs <;> simp [G]

end DimensionGrowth.MovingRadical
