/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualPrimeDeckRank
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzWittCharacterLevels
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing

/-! Every prime-order residual character of an integral binary deck action can
be compared through its Teichmüller lift to the trace in characteristic zero. -/
public noncomputable section
open Module TensorProduct
open scoped TensorProduct
namespace DimensionGrowth.Fourier

private theorem binaryScalarMap_unique {S : Type} [Field S] [CharP S 2] (f h : ℤ_[2] →+* S) : f = h := by
  ext1 a
  have mem := PadicInt.sub_zmodRepr_mem a
  rw [PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at mem
  obtain ⟨b,hb⟩ := mem
  have same (u : ℤ_[2] →+* S) : u a = a.zmodRepr := by
    have eq := congrArg u hb
    simpa only [map_sub,map_natCast,map_mul,map_ofNat,CharP.cast_eq_zero,zero_mul,sub_eq_zero] using eq
  exact (same f).trans (same h).symm

private theorem towerEigenspaceRank {R A S V : Type*} [CommRing R] [CommRing A] [Field S]
    [Algebra R A] [Algebra A S] [Algebra R S] [IsScalarTower R A S] [AddCommGroup V] [Module R V]
    (T : Module.End R V) (x : S) :
    finrank S (Module.End.eigenspace ((T.baseChange A).baseChange S) x) =
    finrank S (Module.End.eigenspace (T.baseChange S) x) := by
  let e := AlgebraTensorModule.cancelBaseChange R A S S V
  exact (e.ofSubmodules _ _ (by
    ext y
    rw [Submodule.mem_map_equiv,Module.End.mem_eigenspace_iff,Module.End.mem_eigenspace_iff,
      LinearMap.baseChange_baseChange]
    change e.symm ((T.baseChange S) (e (e.symm y))) = x • e.symm y ↔ _
    rw [e.apply_symm_apply,← e.symm.map_smul,e.symm.injective.eq_iff])).finrank_eq

variable {S G V : Type} [Field S] [Finite S] [CharP S 2] [Algebra ℤ_[2] S]
    [Group G] [Fintype G] [AddCommGroup V] [Module ℤ_[2] V] [Module.Free ℤ_[2] V] [Module.Finite ℤ_[2] V]
    {p : ℕ} [hp : Fact p.Prime] (ρ : Representation ℤ_[2] G V) (χ : G →* Sˣ) (g : G)
    (gen : ∀ h : G, ∃ n : ℕ, g ^ n = h) (order : g^p = 1) (odd : Odd (Fintype.card G))
    (prim : IsPrimitiveRoot (χ g).val p)

include gen order odd prim in
/-- A rational trace on the binary lattice determines the rank of every
nontrivial character in its original finite residue coefficient field. -/
theorem wittDeckEigenspaceRank (t : ℚ)
    (trace : algebraMap ℤ_[2] ℚ_[2] (LinearMap.trace ℤ_[2] V (ρ g)) = (t : ℚ_[2]))
    (j : Fin p) (hj : j ≠ 0) :
    finrank S (S ⊗[ℤ_[2]] V) = finrank S (Module.End.eigenspace (extendLattice S ρ g) 1) +
      (p-1) * finrank S (Module.End.eigenspace (extendLattice S ρ g) ((χ g).val^j.val)) := by
  let W := WittVector 2 S
  let F := FractionRing W
  let K := AlgebraicClosure F
  let : Algebra ℤ_[2] W := (Katz.wittBinaryHom S).toAlgebra
  let : Algebra W S := (WittVector.constantCoeff : W →+* S).toAlgebra
  let : IsScalarTower ℤ_[2] W S := IsScalarTower.of_algebraMap_eq' (binaryScalarMap_unique _ _)
  have : CharZero W := charZero_of_injective_algebraMap (Katz.wittBinaryHom_injective S)
  have : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective W F)
  have nonzero : (Fintype.card G : S) ≠ 0 := by
    rw [ne_eq,CharP.cast_eq_zero_iff S 2]
    exact fun hd ↦ (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr hd)
  have unit : IsUnit (Fintype.card G : W) := WittVector.isUnit_of_coeff_zero_ne_zero _ (by
    change (WittVector.constantCoeff : W →+* S) (Fintype.card G) ≠ 0
    rwa [map_natCast])
  let := unit.invertible
  let τ := extendLattice W ρ
  let θ := (Units.map (WittVector.teichmuller 2)).comp χ
  have inj : Function.Injective (algebraMap W K) :=
    (algebraMap F K).injective.comp (IsFractionRing.injective W F)
  have liftPrim : IsPrimitiveRoot (algebraMap W K (θ g).val) p :=
    (prim.map_of_injective (f := WittVector.teichmuller 2)
      (fun _ _ h ↦ congrArg (fun z : W ↦ z.coeff 0) h)).map_of_injective inj
  let q := (algebraMap W K).comp (Katz.wittBinaryHom S)
  let φ : ℚ_[2] →+* K := IsFractionRing.lift (g := q) (inj.comp (Katz.wittBinaryHom_injective S))
  have tr : LinearMap.trace K _ (extendLattice K τ g) = (t : K) := by
    change LinearMap.trace K _ (((ρ g).baseChange W).baseChange K) = _
    rw [LinearMap.trace_baseChange,LinearMap.trace_baseChange]
    calc
      q _ = φ (algebraMap ℤ_[2] ℚ_[2] _) := (IsFractionRing.lift_algebraMap _ _).symm
      _ = (t : K) := by rw [trace,map_ratCast]
  have balance := residualPrimeDeckEigenspaceRank τ θ g gen order K S liftPrim t tr j hj
  change finrank S (S ⊗[W] (W ⊗[ℤ_[2]] V)) =
    finrank S (Module.End.eigenspace (((ρ g).baseChange W).baseChange S) 1) +
    (p-1) * finrank S (Module.End.eigenspace (((ρ g).baseChange W).baseChange S) ((χ g).val^j.val)) at balance
  rw [towerEigenspaceRank,towerEigenspaceRank] at balance
  exact (AlgebraTensorModule.cancelBaseChange ℤ_[2] W S S V).finrank_eq.symm.trans balance

end DimensionGrowth.Fourier
