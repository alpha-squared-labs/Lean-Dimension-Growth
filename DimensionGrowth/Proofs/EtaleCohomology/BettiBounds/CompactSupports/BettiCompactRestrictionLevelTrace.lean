/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LevelChangeDuality
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LevelDevissage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.CurveLisseLevelDuality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.TopCohomologyCountAlgClosed

/-! The finite cyclic top compact group makes the reduction of any injective
trace injective, even for a nonproper smooth variety. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor Stacks.EtaleCohomology.LevelChange
namespace DimensionGrowth.BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)] {U : Scheme.{0}}
    [IrreducibleSpace U] [TopologicalSpace.NoetherianSpace U]
    (d : ℕ) (f : U ⟶ Spec (.of K)) [SmoothOfRelativeDimension d f] (j : CompactificationOf (Over.mk f))
    (m : ℕ) [NeZero m]
local notation "Λ" => ZMod (2^m)
local notation "J" n:arg => etaleModuleExtensionByZero.{0,0} (ZMod n) j.immersion
local notation "D" n:arg => (J n).obj (unitSheaf (X:=U) n)
local notation "A" n:arg => unitSheaf (X:=j.space) n
local notation "hdv" => dvd_pow_self_of_neZero (p:=2) (m:=m)

omit [NeZero (2:K)] in
private theorem compactTop_card (n : ℕ) [NeZero n] (unit : IsUnit (n:K)) :
    Nat.card (Ext (A n) (D n) (2*d)) = n := by
  obtain ⟨e⟩ := nonempty_ext_top_addEquiv_zmod_of_isAlgClosed n unit d U f j
  rw [Nat.card_congr e.toEquiv,Nat.card_zmod]

omit [NeZero (2:K)] in
private theorem compactTop_card_restrict (n k : ℕ) [NeZero n] [NeZero k] (nk : n ∣ k) (unit : IsUnit (n:K)) :
    Nat.card (Ext (A k) ((restrict j.space nk).obj (D n)) (2*d)) = n := by
  let h := Equiv.ofBijective _ (LevelChange.extMap_bijective j.space nk (D n) (2*d))
  exact (Nat.card_congr h.symm).trans (compactTop_card d f j n unit)

theorem smoothCompactLevelTrace_injective
    (t : Ext (A (2^m)) (D (2^m)) (2*d) →+ Λ) (ht : Function.Injective t) :
    Function.Injective (levelTrace j.space (hdv) t) := by
  let ΛX := A (2^m)
  let T := D (2^m)
  let ε := torsionCounit j.space T
  let SS := ShortComplex.mk ε (cokernel.π ε) (cokernel.condition ε)
  have seq : SS.ShortExact := { exact := ShortComplex.exact_cokernel ε }
  have h2 := (NeZero.ne (2:K)).isUnit
  have hpow (a : ℕ) : IsUnit (((2^a : ℕ):K)) := by simpa using h2.pow a
  let u := (nonempty_coextend_extensionByZero_iso (p:=2) (m:=m) j.immersion (unitSheaf (X:=U) (2^m))).some ≪≫
    (J 2).mapIso (unitSheafCoextendIso U 2 m).symm
  let nk : 2^(m-1) ∣ 2^m := pow_dvd_pow _ (Nat.sub_le _ _)
  let e₁ := (nonempty_cokernel_torsionCounit_extensionByZero_iso (p:=2) (m:=m) j.immersion
    (unitSheaf (X:=U) (2^m)) (Iso.refl T)).some
  let e₂ := (J (2^m)).mapIso (nonempty_cokernel_torsionCounit_unitSheaf_iso (p:=2) (m:=m) U nk).some
  let e₃ := (etaleModuleExtensionByZeroRestrictScalars (ZMod.castHom nk (ZMod (2^(m-1)))) j.immersion).app
    (unitSheaf (X:=U) (2^(m-1)))
  let v := e₁ ≪≫ e₂ ≪≫ e₃
  have hA : Nat.card (Ext ΛX SS.X₁ (2*d)) = 2 :=
    (Nat.card_congr (Equiv.ofBijective _ (Stacks.ExtAdjunction.postcomp_mk₀_bijective_of_isIso
      (X:=ΛX) ((restrict j.space (hdv)).map u.hom) (2*d)))).trans (compactTop_card_restrict d f j _ _ (hdv) h2)
  have hB : Nat.card (Ext ΛX SS.X₂ (2*d)) = 2^m := compactTop_card d f j _ (hpow m)
  have hC : Nat.card (Ext ΛX SS.X₃ (2*d)) = 2^(m-1) :=
    (Nat.card_congr (Equiv.ofBijective _ (Stacks.ExtAdjunction.postcomp_mk₀_bijective_of_isIso
      (X:=ΛX) v.hom (2*d)))).trans (compactTop_card_restrict d f j _ _ nk (hpow (m-1)))
  have : Finite (Ext ΛX SS.X₁ (2*d)) := Nat.finite_of_card_ne_zero (by rw [hA]; decide)
  have : Finite (Ext ΛX SS.X₂ (2*d)) := Nat.finite_of_card_ne_zero (by rw [hB]; positivity)
  have : Finite (Ext ΛX SS.X₃ (2*d)) := Nat.finite_of_card_ne_zero (by rw [hC]; positivity)
  have inj : Function.Injective ((Ext.mk₀ ε).postcomp ΛX (add_zero (2*d))) :=
    injective_of_card_mul_le _ ((Ext.mk₀ SS.g).postcomp ΛX (add_zero (2*d)))
      (fun b hb ↦ Ext.covariant_sequence_exact₂ ΛX seq b hb)
      (by rw [hA,hB,hC,←pow_succ',Nat.sub_add_cancel (NeZero.one_le (n:=m))])
  have key (z) : levelTrace j.space (hdv) t z =
      t ((LevelChange.extMap j.space (hdv) _ (2*d) z).comp (Ext.mk₀ ε) (add_zero (2*d))) := by
    rw [levelTrace_apply,Stacks.ExtAdjunction.extMap_apply,LevelChange.extMap_apply,Ext.comp_assoc_of_third_deg_zero]
  intro z z' eq
  rw [key,key] at eq
  exact (LevelChange.extMap_bijective j.space (hdv) _ (2*d)).1 (inj (ht eq))

end DimensionGrowth.BettiPhaseGraph
