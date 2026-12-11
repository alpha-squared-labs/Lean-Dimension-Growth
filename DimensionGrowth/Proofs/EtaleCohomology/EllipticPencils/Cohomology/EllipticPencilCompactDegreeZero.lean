/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactDegreeZero
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernaryEllipticOpen
public import TauCeti.AlgebraicGeometry.Compactification.Basic
public import Mathlib.Algebra.Polynomial.Degree.Units

/-! The discriminant open of the fixed-square elliptic pencil has vanishing
finite-coefficient compactly supported `H⁰` in every proper compactification.
The boundary is produced from the nonconstant discriminant, including over
fields where it has no rational root. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial

namespace DimensionGrowth.EtaleCompactSections

section
variable {k : Type} [CommRing k]

/-- The principal open of the affine parameter line. -/
abbrev parameterOpen (D : k[X]) := Spec (.of (Localization.Away D))

abbrev parameterInclusion (D : k[X]) : parameterOpen D ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (algebraMap k[X] (Localization.Away D)))

/-- The structure morphism of the punctured parameter line over its base ring. -/
abbrev parameterStructure (D : k[X]) : parameterOpen D ⟶ Spec (.of k) :=
  parameterInclusion D ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* k[X]))

end

variable {k : Type} [Field k]

/-- A nonconstant polynomial gives a non-proper principal open. A maximal
ideal containing the polynomial supplies a missing closed point, whereas
the image of this open in the separated affine line is dense. -/
theorem parameterStructure_not_proper (D : k[X]) (positive : D.natDegree ≠ 0) :
    ¬ IsProper (parameterStructure D) := by
  intro proper
  have nz : D ≠ 0 := fun hz ↦ positive (hz ▸ natDegree_zero)
  have : IsDomain (Localization.Away D) := Localization.Away.isDomain nz
  have hproper : IsProper (parameterInclusion D) :=
    IsProper.of_comp (parameterInclusion D) (Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* k[X])))
  have dense : Dense (Set.range (parameterInclusion D)) :=
    (parameterInclusion D).isOpenEmbedding.isOpenMap.isOpen_range.dense (Set.range_nonempty _)
  have full : Set.range (parameterInclusion D) = Set.univ :=
    (parameterInclusion D).isClosedMap.isClosed_range.closure_eq.symm.trans dense.closure_eq
  have dnu : ¬ IsUnit D := fun hu ↦ positive (natDegree_eq_zero_of_isUnit hu)
  obtain ⟨M,hM,hm⟩ := (Ideal.span ({D} : Set k[X])).exists_le_maximal
    (mt Ideal.span_singleton_eq_top.mp dnu)
  let p : PrimeSpectrum k[X] := ⟨M,hM.isPrime⟩
  have hmem : p ∈ Set.range (parameterInclusion D) := full ▸ Set.mem_univ _
  change p ∈ Set.range (PrimeSpectrum.comap (algebraMap k[X] (Localization.Away D))) at hmem
  rw [PrimeSpectrum.localization_away_comap_range (Localization.Away D) D] at hmem
  exact (PrimeSpectrum.mem_basicOpen D p).mp hmem (hm (Ideal.subset_span (by simp)))

/-- A non-proper interior must meet its boundary in the closure, even in a
compactification with extra components disjoint from the interior. -/
theorem exists_boundary_specialization {X Y : Scheme.{0}} {f : X ⟶ Y}
    (C : TauCeti.Compactification f) (nf : ¬ IsProper f) :
    ∃ x ∈ closure (Set.range C.j), x ∉ Set.range C.j := by
  by_contra! h
  have hc : IsClosed (Set.range C.j) := closure_subset_iff_isClosed.mp fun x hx ↦ h x hx
  have : IsClosedImmersion C.j := IsClosedImmersion.of_isPreimmersion C.j hc
  apply nf
  rw [← C.obj.ι_π]
  exact inferInstanceAs (IsProper (C.j ≫ C.p))

/-- On every compactification in TauCeti's category, `H⁰(S,j_!F)` for
this principal open vanishes for any locally constant module sheaf. -/
theorem puncturedLine_compactDegreeZero (D : k[X]) (positive : D.natDegree ≠ 0)
    (C : TauCeti.Compactification (parameterStructure D)) {R : Type} [Ring R]
    (F : Sheaf (parameterOpen D).smallEtaleTopology (ModuleCat.{0} R)) {P : ObjectProperty (ModuleCat.{0} R)}
    (lisse : F.IsLocallyConstantIn _ P) : Subsingleton (Sheaf.H.{0} ((sheafCompose C.Xbar.smallEtaleTopology
      (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})).obj ((extensionByZero C.j R).obj F)) 0) := by
  have : IsDomain (Localization.Away D) := Localization.Away.isDomain (fun hz ↦ positive (hz ▸ natDegree_zero))
  have : PreirreducibleSpace (parameterOpen D) := inferInstanceAs (PreirreducibleSpace (PrimeSpectrum (Localization.Away D)))
  exact compactDegreeZero C.j (exists_boundary_specialization C (parameterStructure_not_proper D positive)) F lisse

/-- The genuine compactly supported degree-zero cohomology for the pencil's
degree-eight discriminant open. This applies to each finite lisse coefficient
system over any residue field of characteristic different from two and three. -/
theorem _root_.DimensionGrowth.FixedSquareEllipticOpen.compactDegreeZero
    [NeZero (2 : k)] [NeZero (3 : k)] (m d e : k)
    (C : TauCeti.Compactification (parameterStructure (fixedSquareDiscriminant m d e)))
    {R : Type} [Ring R] (F : Sheaf (Spec (.of (FixedSquareEllipticOpen.Ring m d e))).smallEtaleTopology
      (ModuleCat.{0} R)) {P : ObjectProperty (ModuleCat.{0} R)} (lisse : F.IsLocallyConstantIn _ P) :
    Subsingleton (Sheaf.H.{0} ((sheafCompose C.Xbar.smallEtaleTopology
      (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})).obj ((extensionByZero C.j R).obj F)) 0) :=
  puncturedLine_compactDegreeZero _ (by rw [fixedSquareDiscriminant_degree]; decide) C F lisse

end DimensionGrowth.EtaleCompactSections
