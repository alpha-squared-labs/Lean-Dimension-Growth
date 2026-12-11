/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactPointClasses

/-! Ordinary first binary cohomology of a proper geometric curve, with
the unit term of the Kummer sequence computed on the full small site. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EtaleCompactSections

variable (C : Scheme.{0})

/-- The degree-one Kummer map identifies root-of-unity cohomology with
Picard torsion whenever the power map on global units is surjective. -/
def smallKummer_firstTorsionEquiv (n : ℕ) (pos : 0 < n) (unit : IsUnit (n : Γ(C,⊤)))
    (powers : ∀ x : Sheaf.H.{0} (etaleUnits C) 0, ∃ y, n • y = x) :
    Sheaf.H.{0} (etaleRoots C n) 1 ≃+
      (nsmulAddMonoidHom (α := Sheaf.H.{0} (etaleUnits C) 1) n).ker := by
  let L := smallKummerComplex C n
  let short := smallKummer_shortExact C n pos unit
  let i := Sheaf.H.map L.f 1
  have ex := (ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₂' short 1)
  let lift := i.codRestrict (nsmulAddMonoidHom (α := Sheaf.H.{0} (etaleUnits C) 1) n).ker
    fun x ↦ (smallKummer_power_cohomology C n 1 (i x)).symm.trans ((ex (i x)).mpr ⟨x,rfl⟩)
  have inj : Function.Injective i := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a,ha⟩ := Sheaf.H.longSequence_exact₁ short x hx (n₀ := 0) rfl
    exact ha.symm.trans ((smallKummer_boundary_zero_iff C n pos unit 0 a).mpr (powers a))
  refine AddEquiv.ofBijective lift ⟨fun _ _ eq ↦ inj (congrArg Subtype.val eq),?_⟩
  rintro ⟨x,hx⟩
  obtain ⟨a,ha⟩ := Sheaf.H.longSequence_exact₂ short x ((smallKummer_power_cohomology C n 1 x).trans hx)
  exact ⟨a,Subtype.ext ha⟩

variable {k : Type} [Field k] [IsAlgClosed k] [IsIntegral C] (f : C ⟶ Spec (.of k)) [IsProper f]

/-- Degree-zero étale unit cohomology consists of the ground-field units.
The argument specializes the global integrality calculation in TauCeti,
`Scheme.Modules.isIntegral_baseRingToGlobalSections`, to an integral source. -/
def properEtaleGlobalUnits : Sheaf.H.{0} (etaleUnits C) 0 ≃+ Additive kˣ := by
  let c := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  let s := f.appTop.hom.comp c.toRingHom
  letI := s.toAlgebra
  have : Algebra.IsIntegral k Γ(C,⊤) :=
    ⟨RingHom.isIntegral_respectsIso.2 f.appTop.hom (e := c) (isIntegral_appTop_of_universallyClosed f)⟩
  let e := (RingEquiv.ofBijective s (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := Γ(C,⊤)))).symm
  let t : IsTerminal (baseObject C) := IsTerminal.ofUniqueHom (fun V ↦ toBase V) (fun _ h ↦ eq_toBase h)
  exact (Sheaf.H.equiv₀ (etaleUnits C) t).trans (Units.mapEquiv e.toMulEquiv).toAdditive

/-- The first ordinary binary cohomology is exactly the two-torsion of
the actual étale Picard group over algebraically closed constants. -/
def properModTwoFirstPicardTorsion [NeZero (2 : k)] :
    Sheaf.H.{0} (constantModTwoAbelian C) 1 ≃+
      (nsmulAddMonoidHom (α := Sheaf.H.{0} (etaleUnits C) 1) 2).ker := by
  let two := twoUnit_of_base f
  refine ((Sheaf.functorH.{0} C.smallEtaleTopology 1).mapIso (etaleModTwoRootsIso C two)).addCommGroupIsoToAddEquiv.trans
    (smallKummer_firstTorsionEquiv C 2 (by decide) two ?_)
  let e := properEtaleGlobalUnits C f
  intro x
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq ((e x).toMul : k) (by decide : 0 < 2)
  have nz : a ≠ 0 := by rintro rfl; exact (e x).toMul.ne_zero (by simpa using ha.symm)
  refine ⟨e.symm (Additive.ofMul (Units.mk0 a nz)),e.injective ?_⟩
  rw [map_nsmul,e.apply_symm_apply]
  exact congrArg Additive.ofMul (Units.ext ha)

end DimensionGrowth.EtaleCompactSections
