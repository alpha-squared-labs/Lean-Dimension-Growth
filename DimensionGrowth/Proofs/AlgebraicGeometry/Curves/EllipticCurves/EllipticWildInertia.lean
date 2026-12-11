/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticTwoAdicTate
public import Mathlib.GroupTheory.PGroup
import Mathlib.Topology.Algebra.OpenSubgroup

/-! Tameness of the actual two-adic torsion representation at every
place of residue characteristic greater than three. A prescribed wild
action is tested on finite Galois extensions containing the coordinates
of each torsion point. -/

@[expose] public noncomputable section
open scoped Classical WeierstrassCurve
namespace DimensionGrowth.EllipticArtinSchreier

variable {p : ℕ} [hp : Fact p.Prime] {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

private theorem coprime_twentyFour (large : 3 < p) (n : ℕ) : p.Coprime (24^n) := by
  have two : p.Coprime 2 := hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have three : p.Coprime 3 := hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) large)
  exact ((two.pow_right 3).mul_right three).pow_right n

/-- Testing the action on every finite Galois extension of K(t)
suffices: an element with p-power image at all levels fixes the Tate module. -/
theorem finitePImages_fixesTate {K : Type} [Field K] [CharP K p] (large : 3 < p)
    (W : WeierstrassCurve (RatFunc K)) (g : GeometricGroup K)
    (wild : ∀ D : FiniteGaloisIntermediateField (RatFunc K) (GenericPoint K),
      ∃ I : Subgroup (Gal(D/(RatFunc K))), IsPGroup p I ∧ AlgEquiv.restrictNormalHom D g ∈ I) :
    curveTateAction W g = 1 := by
  let F := RatFunc K
  let Ω := GenericPoint K
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have two : (2:Ω) ≠ 0 := fun h ↦ (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p))
    ((CharP.cast_eq_zero_iff Ω p 2).mp (by simpa using h))
  apply curveTateAction_one_of_torsion
  intro n P torsion
  cases P with
  | zero => rfl
  | some x y nonsingular =>
    let D := FiniteGaloisIntermediateField.adjoin F ({x,y} : Set Ω)
    let L := D.toIntermediateField
    have hx : x ∈ L := FiniteGaloisIntermediateField.subset_adjoin F _ (by simp)
    have hy : y ∈ L := FiniteGaloisIntermediateField.subset_adjoin F _ (by simp)
    let res := AlgEquiv.restrictNormalHom (F:=F) (K₁:=Ω) L
    obtain ⟨I,group,inside⟩ := wild D
    obtain ⟨b,pow_eq⟩ := (group.powEquiv (coprime_twentyFour large n)).surjective ⟨res g,inside⟩
    obtain ⟨a,lift⟩ := AlgEquiv.restrictNormalHom_surjective (F:=F) (K₁:=L) Ω b.val
    have same : res (a^(24^n)) = res g := by
      rw [map_pow, show res a = b.val from lift]
      exact congrArg Subtype.val pow_eq
    have coordinates (c : L) : g c = (a^(24^n)) c := by
      have h := congrArg (fun σ : Gal(L/F) ↦ ((σ c : L) : Ω)) same.symm
      change ((res g c : L) : Ω) = ((res (a^(24^n)) c : L) : Ω) at h
      rw [AlgEquiv.restrictNormalHom_apply,AlgEquiv.restrictNormalHom_apply] at h
      exact h
    have fixed := pointMotion_pow W two a n (.some x y nonsingular) torsion
    change WeierstrassCurve.Affine.Point.some (g x) (g y) _ = _
    change WeierstrassCurve.Affine.Point.some ((a^(24^n)) x) ((a^(24^n)) y) _ = _ at fixed
    have xeq := coordinates ⟨x,hx⟩
    have yeq := coordinates ⟨y,hy⟩
    exact (WeierstrassCurve.Affine.Point.some.injEq .. |>.mpr ⟨xeq,yeq⟩).trans fixed

/-- Every continuous pro-p action fixes the integral two-adic Tate
module. Here being pro-p is expressed on all open normal quotients. -/
theorem proP_fixesTate {K : Type} [Field K] [CharP K p] (large : 3 < p)
    (W : WeierstrassCurve (RatFunc K)) (ι : Γ →* GeometricGroup K) (continuous : Continuous ι)
    (pro : ∀ U : OpenNormalSubgroup Γ, IsPGroup p (Γ ⧸ U.toSubgroup)) (g : Γ) :
    curveTateAction W (ι g) = 1 := by
  apply finitePImages_fixesTate large
  intro D
  let L := D.toIntermediateField
  let res := AlgEquiv.restrictNormalHom (F:=RatFunc K) (K₁:=GenericPoint K) L
  let f := res.comp ι
  have cont : Continuous f := (InfiniteGalois.restrictNormalHom_continuous L).comp continuous
  have ker_open : IsOpen (f.ker : Set Γ) := (isOpen_discrete ({1} : Set (Gal(L/(RatFunc K))))).preimage cont
  let U : OpenNormalSubgroup Γ := ⟨⟨f.ker,ker_open⟩,inferInstance⟩
  exact ⟨f.range,(pro U).of_equiv (QuotientGroup.quotientKerEquivRange f),⟨g,rfl⟩⟩

end DimensionGrowth.EllipticArtinSchreier
