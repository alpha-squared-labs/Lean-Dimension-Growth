/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryOppositeNonzeroRows
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.NormalEndpointPairSum
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryDifferentialRays

/-! At zero ternary displacement both endpoint masks agree. Deleting
their common ternary zero fibre costs at most one row of size q^7,
supported where all five free-coordinate frequencies vanish. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel
variable {k : Type} [Field k] [Fintype k] (M : SixPolarBinaryModel k)

private theorem zeroTernary_coordinates (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 5 × Vec k (2+3)))
    (form : ∀ a w x,eval (e.symm (a,Fin.append w x)) F=dot a (M.ternary.mapValue x)+M.tailValue w x)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h l : Vec k 10) (zero : back (m:=2) (e h).2=0) :
    ∃ t : k → Vec k (2+3) → ℂ,(∀ b z,‖t b z‖≤1) ∧ ∀ V : Set (Vec k 3),
      scalarPiece ψ F {y | back (m:=2) (e y).2∈V} (fun _ _ b r ↦ r≠0 ∧ b= -r) h l=
      if normalCovector e l=0 then (Fintype.card k:ℂ)^3*∑ b : k, ∑ z : Vec k (2+3),
        if back (m:=2) z∈V then t b z else 0 else 0 := by
  classical
  let H (z : Vec k (2+3)) := M.ternary.mapValue (back z)
  let G (z : Vec k (2+3)) := M.tailValue (front z) (back z)
  let t (b : k) (z : Vec k (2+3)) := if b=0 then (0:ℂ) else
    ψ (b*G z+(-b)*(dot (e h).1 (H (z+(e h).2))+G (z+(e h).2))+dot (tangentCovector e l) z)
  have backshift (z : Vec k (2+3)) : back (m:=2) (z+(e h).2)=back (m:=2) z := by
    change back z+back (m:=2) (e h).2=_
    rw [zero,add_zero]
  have Hshift (z) : H (z+(e h).2)=H z := congrArg M.ternary.mapValue (backshift z)
  have vals (a z) : eval (e.symm (a,z)) F=dot a (H z)+G z := by
    have eq := form a (front (m:=2) z) (back (m:=2) z)
    rw [show Fin.append (front (m:=2) z) (back (m:=2) z)=z from Fin.append_castAdd_natAdd ..] at eq
    exact eq
  refine ⟨t,fun b z ↦ by dsimp [t];split_ifs <;> simp,?_⟩
  intro V
  let U := {z : Vec k (2+3) | back (m:=2) z∈V}
  change scalarPiece ψ F {y | (e y).2∈U} _ h l=_
  rw [normalPair_sumCoordinatesOnWhere F e U H G vals ψ nt h l (fun _ b r ↦ r≠0 ∧ b= -r)]
  have nq : (Fintype.card k:ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [show (Fintype.card k:ℂ)⁻¹^2*(Fintype.card k:ℂ)^5=(Fintype.card k:ℂ)^3 by field_simp]
  by_cases nv : normalCovector e l=0
  · rw [ite_eq_left nv]
    apply congrArg ((Fintype.card k:ℂ)^3*·)
    apply Finset.sum_congr rfl
    intro b _
    by_cases nb : b=0
    · subst b
      simp [t]
    rw [Finset.sum_eq_single (-b)]
    · apply Finset.sum_congr rfl
      intro z _
      simp [U,backshift,Hshift,t,nb,nv]
    · intro r _ diff
      have nr : b≠ -r := fun eq ↦ diff (by rw [eq,neg_neg])
      simp [nr]
    · simp
  rw [ite_eq_right nv]
  have void (b r : k) (z : Vec k (2+3)) : ¬(((z∈U ∧ z+(e h).2∈U) ∧ r≠0 ∧ b= -r) ∧
      b • H z+r • H (z+(e h).2)= -normalCovector e l) := by
    rintro ⟨⟨_,_,rfl⟩,eq⟩
    exact nv (by simpa [Hshift] using eq.symm)
  simp [void]

private theorem zeroFibre_card (M : SixPolarBinaryModel k) :
    (Finset.univ.filter (fun z : Vec k (2+3) ↦ M.ternary.mapValue (back (m:=2) z)=0)).card≤(Fintype.card k)^3 := by
  classical
  obtain ⟨r,eq⟩ := fiveTernary_zeroFibre M.ternary (by decide)
  have read (z) : M.ternary.mapValue z=0 ↔ z∈k ∙ r := Set.ext_iff.mp eq z
  let V := Finset.univ.filter (fun z : Vec k (2+3) ↦ M.ternary.mapValue (back (m:=2) z)=0)
  let f (x : Vec k 2 × k) : Vec k (2+3) := Fin.append x.1 (x.2 • r)
  have subset : V⊆Finset.univ.image f := by
    intro z hz
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ((read _).mp (Finset.mem_filter.mp hz).2)
    refine Finset.mem_image.mpr ⟨(front z,c),Finset.mem_univ _,?_⟩
    change Fin.append (front (m:=2) z) (c • r)=z
    rw [hc]
    exact Fin.append_castAdd_natAdd
  apply (Finset.card_le_card subset).trans (Finset.card_image_le.trans ?_)
  simp [pow_succ]

theorem scalarPiece_zeroTernary_maskError (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 5 × Vec k (2+3)))
    (form : ∀ a w x,eval (e.symm (a,Fin.append w x)) F=dot a (M.ternary.mapValue x)+M.tailValue w x)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h l : Vec k 10) (zero : back (m:=2) (e h).2=0) :
    let Z (V : Set (Vec k 10)) := scalarPiece ψ F V (fun _ _ b r ↦ r≠0 ∧ b= -r) h l
    let diff := Z Set.univ-Z {y | M.ternary.mapValue (back (m:=2) (e y).2)≠0}
    (normalCovector e l≠0 → diff=0) ∧ ‖diff‖≤(residueSize k)^7 := by
  classical
  obtain ⟨t,small,rep⟩ := M.zeroTernary_coordinates F e form ψ nt h l zero
  let V := {x : Vec k 3 | M.ternary.mapValue x≠0}
  have all := rep Set.univ
  have mask := rep V
  rw [show {y : Vec k 10 | back (m:=2) (e y).2∈V}={y | M.ternary.mapValue (back (m:=2) (e y).2)≠0} from rfl] at mask
  rw [show {y : Vec k 10 | back (m:=2) (e y).2∈(Set.univ : Set (Vec k 3))}=Set.univ from rfl] at all
  dsimp only
  rw [all,mask]
  constructor
  · intro nv
    simp [nv]
  by_cases nv : normalCovector e l=0
  · simp only [nv,ite_true,Set.mem_univ]
    rw [←mul_sub,←Finset.sum_sub_distrib,norm_mul,norm_pow,Complex.norm_natCast]
    let q := residueSize k
    have q0 : 0≤q := Nat.cast_nonneg _
    have inner (b : k) : ‖(∑ z : Vec k (2+3),t b z)-(∑ z : Vec k (2+3),@ite ℂ (back (m:=2) z∈V) (Classical.propDecidable _) (t b z) 0)‖≤q^3 := by
      let A := Finset.univ.filter (fun z : Vec k (2+3) ↦ M.ternary.mapValue (back (m:=2) z)=0)
      have cut : (∑ z : Vec k (2+3),t b z)-(∑ z : Vec k (2+3),@ite ℂ (back (m:=2) z∈V) (Classical.propDecidable _) (t b z) 0)=∑ z∈A,t b z := by
        rw [←Finset.sum_sub_distrib,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro z _
        by_cases on : M.ternary.mapValue (back (m:=2) z)=0 <;> simp [V,on]
      rw [cut]
      apply (norm_sum_le ..).trans (le_trans (Finset.sum_le_sum (fun z _ ↦ small b z)) ?_)
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
      dsimp only [A,q,residueSize]
      exact_mod_cast M.zeroFibre_card
    change q^3*‖_‖≤_
    apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (Finset.sum_le_sum (fun b _ ↦ inner b))) (pow_nonneg q0 3)).trans_eq
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change q^3*(q*q^3)=q^7
    ring
  simp only [ite_eq_right nv,sub_self,norm_zero]
  exact pow_nonneg (Nat.cast_nonneg _) _

end DimensionGrowth.SixPolarBinaryModel
