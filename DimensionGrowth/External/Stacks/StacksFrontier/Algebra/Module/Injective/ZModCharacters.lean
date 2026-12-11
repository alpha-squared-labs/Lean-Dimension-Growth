/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.RingTheory.Finiteness.Cardinality
public import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.WayOutPairing

/-! Additive characters of modules over finite cyclic rings. -/

@[expose] public noncomputable section

namespace Stacks.EtaleCohomology

/-! ### Functionals separate the points of a finite `ℤ/m`-module -/

section Separation

/-- `ZMod a` embeds additively into `ZMod m` for `a ∣ m`, by `1 ↦ m / a`. -/
theorem exists_injective_zmod_addMonoidHom {a m : ℕ} (hm : m ≠ 0) (ham : a ∣ m) :
    ∃ j : ZMod a →+ ZMod m, Function.Injective j := by
  obtain ⟨d, rfl⟩ := ham
  have hd : d ≠ 0 := right_ne_zero_of_mul hm
  let g : ℤ →+ ZMod (a * d) := (d : ℤ) • Int.castAddHom (ZMod (a * d))
  have hg : g a = 0 := by
    change (d : ℤ) • ((a : ℤ) : ZMod (a * d)) = 0
    rw [zsmul_eq_mul, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [mul_comm]
  refine ⟨ZMod.lift a ⟨g, hg⟩, (ZMod.lift_injective a).2 fun z hz => ?_⟩
  have hz' : (((d : ℤ) * z : ℤ) : ZMod (a * d)) = 0 := by rwa [Int.cast_mul, ← zsmul_eq_mul]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz'
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hz'
  rw [mul_comm (a : ℤ)] at hz'
  exact (mul_dvd_mul_iff_left (by exact_mod_cast hd)).1 hz'

/-- **Functionals separate the points of a finite `ℤ/m`-module.** -/
theorem exists_zmodLinearMap_apply_ne_zero {m : ℕ} [NeZero m] {M : Type*} [AddCommGroup M]
    [Module (ZMod m) M] [Finite M] {v : M} (hv : v ≠ 0) :
    ∃ χ : M →ₗ[ZMod m] ZMod m, χ v ≠ 0 := by
  obtain ⟨ι, _, p, -, e, ⟨E⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite M
  classical
  have hEv : E v ≠ 0 := fun h => hv (E.injective (h.trans (map_zero E).symm))
  obtain ⟨i, hi⟩ : ∃ i, (E v) i ≠ 0 := not_forall.1 fun h => hEv (DFinsupp.ext h)
  have hkill : ∀ x : M, (m : ℕ) • x = 0 := fun x => by
    rw [← Nat.cast_smul_eq_nsmul (ZMod m), ZMod.natCast_self, zero_smul]
  let ev : M →+ ZMod (p i ^ e i) := (DFinsupp.evalAddMonoidHom i).comp E.toAddMonoidHom
  have hdvd : p i ^ e i ∣ m := by
    let w := E.symm (DirectSum.of (fun i => ZMod (p i ^ e i)) i 1)
    have hw : ev w = 1 := by
      change (E (E.symm (DirectSum.of (fun i => ZMod (p i ^ e i)) i 1))) i = 1
      rw [AddEquiv.apply_symm_apply, DirectSum.of_eq_same]
    have h1 : m • ev w = 0 := by rw [← map_nsmul, hkill, map_zero]
    rw [hw, nsmul_eq_mul, mul_one] at h1
    exact (ZMod.natCast_eq_zero_iff m _).1 h1
  obtain ⟨j, hj⟩ := exists_injective_zmod_addMonoidHom (NeZero.ne m) hdvd
  exact ⟨(j.comp ev).toZModLinearMap m, fun h => hi (hj (h.trans (map_zero j).symm))⟩

end Separation

end Stacks.EtaleCohomology

namespace CategoryTheory.Abelian.Ext

/-- **Characters separate the points of a `ℤ/pᵐ`-module**: the cyclic submodule of `v ≠ 0` is
finite, so carries a character nonzero at `v`, which extends (`ℤ/pᵐ` is self-injective,
`CategoryTheory.Abelian.Ext.exists_extend_zmodPow`). -/
theorem exists_addMonoidHom_zmodPow_apply_ne_zero {p m : ℕ} [Fact p.Prime] {E : Type*}
    [AddCommGroup E] [Module (ZMod (p ^ m)) E] {v : E} (hv : v ≠ 0) :
    ∃ φ : E →+ ZMod (p ^ m), φ v ≠ 0 := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let Hs : Submodule (ZMod (p ^ m)) E := Submodule.span (ZMod (p ^ m)) {v}
  have : Finite Hs := by
    obtain ⟨s, hs⟩ : Hs.FG := Submodule.fg_span_singleton v
    have : Module.Finite (ZMod (p ^ m)) Hs := Module.Finite.iff_fg.2 ⟨s, hs⟩
    exact Module.finite_of_finite (ZMod (p ^ m))
  have hv' : (⟨v, Submodule.mem_span_singleton_self v⟩ : Hs) ≠ 0 := fun h =>
    hv (congrArg Subtype.val h)
  obtain ⟨χ, hχ⟩ := Stacks.EtaleCohomology.exists_zmodLinearMap_apply_ne_zero (m := p ^ m) hv'
  obtain ⟨ψ, hψ⟩ := exists_extend_zmodPow (p := p) (m := m) Hs.toAddSubgroup
    (χ.toAddMonoidHom.comp
        (AddMonoidHom.mk' (fun x : Hs.toAddSubgroup => (⟨x.val, x.property⟩ : Hs))
      (fun _ _ => rfl)))
  exact ⟨ψ, (hψ ⟨v, Submodule.mem_span_singleton_self v⟩).trans_ne hχ⟩

end CategoryTheory.Abelian.Ext

end
