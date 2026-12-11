/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualScalarExtension
public import TauCeti.RepresentationTheory.Pi.Basic
import all TauCeti.RepresentationTheory.Pi.Basic
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierPermutationConductor
import all DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierPolynomialSwan

/-! The permutation class of a character's kernel is the sum of the
distinct powers of that character over its original coefficient field. -/
public noncomputable section
open TauCeti Module
open scoped MonoidAlgebra Classical
namespace DimensionGrowth.Fourier
open ArtinSchreierInfinity
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {S H : Type} [Field S] [Group H] [Finite H]

private theorem residualProd {V W : Type} [AddCommGroup V] [Module S V] [Module.Finite S V]
    [AddCommGroup W] [Module S W] [Module.Finite S W] (ρ : Representation S H V) (σ : Representation S H W) :
    residualClass (FDRep.of (ρ.prod σ)) = residualClass (FDRep.of ρ) + residualClass (FDRep.of σ) := by
  let := Module.Finite.of_restrictScalars_finite S S[H] (ρ.prod σ).asModule
  let := Module.Finite.of_restrictScalars_finite S S[H] ρ.asModule
  let := Module.Finite.of_restrictScalars_finite S S[H] σ.asModule
  unfold residualClass
  rw [← exactK0_fgModuleCat_prod]
  exact ExactK0.of_congr (Representation.prodAsModuleEquiv ρ σ).toFGModuleCatIso

private theorem piLineClass {n : ℕ} (χ : Fin n → H →* Sˣ) :
    residualClass (FDRep.of (Representation.pi (fun i ↦ characterLine (χ i)))) =
      ∑ i, residualClass (FDRep.of (characterLine (χ i))) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    apply ExactK0.of_eq_zero_of_isZero
    apply FGModuleCat.isZero_iff_subsingleton.mpr
    exact inferInstanceAs (Subsingleton (Fin 0 → S))
  | succ n ih =>
    let σ := Representation.pi (fun i : Fin n ↦ characterLine (χ i.succ))
    let τ := Representation.pi (fun i ↦ characterLine (χ i))
    let e : τ.Equiv ((characterLine (χ 0)).prod σ) := .mk
      (Fin.consLinearEquiv S (fun _ : Fin (n+1) ↦ S)).symm (fun _ ↦ rfl)
    rw [residualClass_of_equiv (FDRep.of τ) (FDRep.of ((characterLine (χ 0)).prod σ)) e,
      residualProd, Fin.sum_univ_succ, ih (fun i ↦ χ i.succ)]

variable (χ : H →* Sˣ)
local notation "Q₁" => H ⧸ χ.ker
local notation "I₁" => Fin (Nat.card (H ⧸ χ.ker))
private def kernelColumn (i : I₁) : (Q₁) →* S :=
  (Units.coeHom S).comp ((QuotientGroup.kerLift χ) ^ i.val)⁻¹

private theorem kernelColumn_injective : Function.Injective (kernelColumn χ) := by
  let φ := QuotientGroup.kerLift χ
  let : IsCyclic (Q₁) := isCyclic_of_injective_ringHom ((Units.coeHom S).comp φ)
    (Units.val_injective.comp (QuotientGroup.kerLift_injective χ))
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α:=(Q₁))
  have ord : orderOf (φ g) = Nat.card (Q₁) := (orderOf_injective φ (QuotientGroup.kerLift_injective χ) g).trans
    (orderOf_eq_card_of_forall_mem_zpowers hg)
  intro i j eq
  have eq' : (φ g ^ i.val)⁻¹ = (φ g ^ j.val)⁻¹ :=
    Units.ext (DFunLike.congr_fun eq g)
  apply Fin.ext (pow_injOn_Iio_orderOf (x:=φ g) _ _ (inv_injective eq'))
  · change i.val < orderOf (φ g)
    rw [ord]
    exact i.isLt
  · change j.val < orderOf (φ g)
    rw [ord]
    exact j.isLt

/-- The full coset function space diagonalized over the field where the
character takes values. Coset translation acts by the positive powers
of the character on the inverse-character basis. -/
def kernelPermutationEquiv : (Representation.pi (fun i : I₁ ↦ characterLine (χ ^ i.val))).Equiv
    (sheetPermutationAction S H (Q₁)) := by
  let := Fintype.ofFinite (Q₁)
  let C := kernelColumn χ
  have li := (linearIndependent_monoidHom (Q₁) S).comp C (kernelColumn_injective χ)
  let b := basisOfLinearIndependentOfCardEqFinrank' (fun i ↦ (C i : (Q₁) → S)) li
    (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Nat.card_eq_fintype_card])
  have col (i : I₁) : b i = (C i : (Q₁) → S) :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' ..) i
  refine .mk b.equivFun.symm fun h ↦ ?_
  apply LinearMap.ext
  intro v
  funext x
  change (b.equivFun.symm (fun i : I₁ ↦ ((χ h)^i.val : Sˣ) * (v i : S))) x =
    (b.equivFun.symm v) (h⁻¹ • x)
  simp only [Basis.equivFun_symm_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col]
  apply Finset.sum_congr rfl
  intro i _
  have shift : h⁻¹ • x = (QuotientGroup.mk' χ.ker h)⁻¹ * x := by
    induction x using Quotient.inductionOn with | _ x => rfl
  rw [shift,map_mul,map_inv]
  have val : C i (QuotientGroup.mk' χ.ker h) = (((χ h) ^ i.val : Sˣ)⁻¹ : Sˣ) := rfl
  rw [val,Units.val_inv_eq_inv_val,inv_inv]
  ring

/-- The actual quotient permutation class in the modular Grothendieck
group. The orders may be composite and the ambient group nonabelian. -/
theorem kernelPermutationClass :
    permK0 S H (Q₁) = ∑ i : I₁, residualClass (FDRep.of (characterLine (χ ^ i.val))) := by
  rw [← functionPermutationClass,← piLineClass]
  exact (residualClass_of_equiv (FDRep.of (Representation.pi (fun i : I₁ ↦ characterLine (χ ^ i.val))))
    (FDRep.of (sheetPermutationAction S H (Q₁))) (kernelPermutationEquiv χ)).symm

omit [Finite H] in
private theorem characterPowZero (ν : H →* Sˣ) : ν ^ (0:ℕ) = 1 :=
  MonoidHom.ext fun g ↦ (show (ν g) ^ (0:ℕ) = 1 from _root_.pow_zero _)

omit [Finite H] in
private theorem characterPowOne (ν : H →* Sˣ) : ν ^ (1:ℕ) = ν :=
  MonoidHom.ext fun g ↦ (show (ν g) ^ (1:ℕ) = ν g from _root_.pow_one _)

private theorem unitCharacterClass :
    residualClass (FDRep.of (characterLine (1 : H →* Sˣ))) = 1 := by
  let e : (characterLine (1 : H →* Sˣ)).Equiv (Representation.trivial S H S) :=
    .mk (LinearEquiv.refl S S) (fun g ↦ by apply LinearMap.ext; intro x; change 1 * x = x; exact one_mul _)
  rw [residualClass_of_equiv (FDRep.of (characterLine (1 : H →* Sˣ)))
    (FDRep.of (Representation.trivial S H S)) e, residualClass_trivial]
  simp

/-- At index three the quotient permutation module consists of the trivial
line, the original line, and its square. -/
theorem kernelPermutationClass_three (index : χ.ker.index = 3) :
    permK0 S H (Q₁) = 1 + residualClass (FDRep.of (characterLine χ)) +
      residualClass (FDRep.of (characterLine (χ^2))) := by
  let W (i : ℕ) := residualClass (FDRep.of (characterLine (χ ^ i)))
  have zero : W 0 = 1 := by unfold W; rw [characterPowZero χ,unitCharacterClass]
  have one : W 1 = residualClass (FDRep.of (characterLine χ)) := by unfold W; rw [characterPowOne χ]
  have eq := kernelPermutationClass χ
  change _ = ∑ i : Fin χ.ker.index, W i.val at eq
  rw [index,Fin.sum_univ_three] at eq
  exact eq.trans (congrArg₂ (·+·) (congrArg₂ (·+·) zero one) (rfl : W 2 = _))

variable {M : Type} [AddCommGroup M] [IsAddTorsionFree M]
    (f : ExactK0 (finiteModulesExactStructure S[H]) →+ M)

/-- The cubic test is removed whenever its two nontrivial character values
agree and the two permutation tests already vanish. -/
theorem characterDefect_zero_of_index_three (index : χ.ker.index = 3)
    (perm : f (permK0 S H (Q₁)) = 0) (unit : f 1 = 0)
    (conj : f (residualClass (FDRep.of (characterLine χ))) =
      f (residualClass (FDRep.of (characterLine (χ^2))))) :
    f (residualClass (FDRep.of (characterLine χ))) = 0 := by
  rw [kernelPermutationClass_three χ index,map_add,map_add,unit,zero_add,←conj,←two_nsmul] at perm
  exact eq_of_nsmul_eq_nsmul_of_addCommute (n:=2) (by decide) (AddCommute.all _ _) (by simpa using perm)

/-- If an additive invariant is constant on character lines with the same
kernel, its values on all of those lines are detected by kernel quotient
permutations. This works for every finite group and every scalar character. -/
theorem characterDefect_zero_of_sameKernel
    (perm : ∀ ν : H →* Sˣ, f (permK0 S H (H ⧸ ν.ker)) = 0)
    (same : ∀ α β : H →* Sˣ, α.ker = β.ker →
      f (residualClass (FDRep.of (characterLine α))) = f (residualClass (FDRep.of (characterLine β)))) :
    f (residualClass (FDRep.of (characterLine χ))) = 0 := by
  classical
  let v (ν : H →* Sˣ) := f (residualClass (FDRep.of (characterLine ν)))
  suffices all : ∀ n, ∀ ν : H →* Sˣ, ν.ker.index = n → v ν = 0 from all _ χ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ν index
    let hit (i : Fin n) := (ν ^ i.val).ker = ν.ker
    have sum := perm ν
    rw [kernelPermutationClass,map_sum] at sum
    change ∑ i : Fin ν.ker.index, v (ν ^ i.val) = 0 at sum
    rw [index] at sum
    have term (i : Fin n) : v (ν^i.val) = if hit i then v ν else 0 := by
      by_cases eq : hit i
      · rw [ite_eq_left eq]
        exact same _ _ eq
      · rw [ite_eq_right eq]
        apply ih (ν^i.val).ker.index _ _ rfl
        refine (Subgroup.index_strictAnti ?_).trans_eq index
        apply lt_of_le_of_ne _ (Ne.symm eq)
        intro h hh
        change (ν h)^i.val = 1
        rw [show ν h = 1 from hh,one_pow]
    simp_rw [term] at sum
    rw [←Finset.sum_filter,Finset.sum_const] at sum
    suffices nz : (Finset.univ.filter hit).card ≠ 0 by
      exact eq_of_nsmul_eq_nsmul_of_addCommute nz (AddCommute.all _ _) (by simpa using sum)
    apply Finset.card_ne_zero.mpr
    by_cases big : 1 < n
    · exact ⟨⟨1,big⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change (ν^(1:ℕ)).ker = ν.ker; rw [characterPowOne ν]⟩⟩
    · have pos : 0 < n := index ▸ Nat.pos_of_ne_zero ν.ker.index_ne_zero
      have top : ν.ker = ⊤ := Subgroup.index_eq_one.mp (by omega)
      exact ⟨⟨0,pos⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change (ν^(0:ℕ)).ker = ν.ker; rw [characterPowZero ν,top,MonoidHom.ker_one]⟩⟩

end DimensionGrowth.Fourier
