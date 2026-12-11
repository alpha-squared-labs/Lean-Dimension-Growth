/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineCoefficientCriticalDegree
import Mathlib.Data.ENat.Monoid
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.OpenClosedSequence

/-! Stacks 095L and the closed-support step in the affine dimension
induction. For an arbitrary finite-exponent sheaf, removing a closed
affine support preserves cohomology above the adjacent boundary degrees. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth
open EtaleCompactSections Stacks.EtaleCohomology
open scoped EtaleCompactSections.BoundaryCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{1}

variable {X U Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] (j : U ⟶ X) [IsOpenImmersion j]
    (outside : Set.range j.base = (Set.range i.base)ᶜ)

include outside in
/-- Closed-support excision in degrees q+1, using just the two indicated
ordinary groups of the actual restricted sheaf on the closed scheme. -/
theorem fourierClosedSupport_counitBijective (F : Sheaf X.smallEtaleTopology Ab) (q : ℕ)
    (subs : ∀ b ∈ ({q,q+1} : Set ℕ), Subsingleton (Sheaf.H.{1} ((etaleAbelianInverseImage.{0,0} i).obj F) b)) :
    Function.Bijective (Sheaf.H.map ((extensionByZeroAdj.{0,0} j).counit.app F) (q+1)) := by
  obtain ⟨h,ex⟩ := shortExact_extensionByZero_etaleAbelianDirectImage.{0,0} i j outside F
  let G := (etaleAbelianInverseImage.{0,0} i).obj F
  have van (b : ℕ) (hb : b∈({q,q+1} : Set ℕ)) : Subsingleton (Sheaf.H.{1}
      ((etaleAbelianDirectImage.{0,0} i).obj G) b) := by
    have := subs b hb
    exact (fourierFiniteProjection_cohomology i G b).injective.subsingleton
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨c,hc⟩ := Sheaf.H.longSequence_exact₁ ex x hx (n₀:=q) rfl
    rw [← hc,(van q (by simp)).elim c 0,map_zero]
  · intro x
    exact Sheaf.H.longSequence_exact₂ ex x ((van (q+1) (by simp)).elim _ 0)

include outside in
/-- If F vanishes on the open complement, all its ordinary étale
cohomology groups agree with those of its restriction to the closed part. -/
def fourierSupportedOnClosed_cohomology (F : Sheaf X.smallEtaleTopology Ab)
    (zero : IsZero ((etaleRestriction.{0,0} j).obj F)) (q : ℕ) :
    Sheaf.H.{1} F q ≃+ Sheaf.H.{1} ((etaleAbelianInverseImage.{0,0} i).obj F) q := by
  have iso : IsIso ((etaleAbelianInverseImageDirectImageAdj.{0,0} i).unit.app F) := by
    obtain ⟨h,ex⟩ := shortExact_extensionByZero_etaleAbelianDirectImage.{0,0} i j outside F
    have hz := (Stacks.EtaleCohomology.extensionByZero.{0,0} j).map_isZero zero
    have : Mono ((etaleAbelianInverseImageDirectImageAdj.{0,0} i).unit.app F) :=
      ex.exact.mono_g (hz.eq_of_src _ _)
    have : Epi ((etaleAbelianInverseImageDirectImageAdj.{0,0} i).unit.app F) := ex.epi_g
    exact isIso_of_mono_of_epi _
  let v := asIso ((etaleAbelianInverseImageDirectImageAdj.{0,0} i).unit.app F)
  exact ((Sheaf.functorH.{1} X.smallEtaleTopology q).mapIso v).addCommGroupIsoToAddEquiv.trans
    (fourierFiniteProjection_cohomology i ((etaleAbelianInverseImage.{0,0} i).obj F) q)

include outside in
/-- The degree bound on affine e-space controls the localization map
for any closed affine subscheme of dimension at most e. -/
theorem fourierAffineSupport_counitBijective {K : Type} [Field K] [IsAffine Z]
    (f : Z ⟶ Spec (.of K)) [LocallyOfFiniteType f] (m e : ℕ) (dim : topologicalKrullDim Z ≤ e)
    (previous : FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin e) K))) m e)
    (F : Sheaf X.smallEtaleTopology Ab) (ann : m • 𝟙 F=0) (q : ℕ) (high : e<q) :
    Function.Bijective (Sheaf.H.map ((extensionByZeroAdj.{0,0} j).counit.app F) (q+1)) := by
  apply fourierClosedSupport_counitBijective i j outside F q
  intro b hb
  have bound := fourierAffineAnnihilatorBound_of_oneSpace m e previous f dim
  let G := etaleAbelianInverseImage.{0,0} i
  have : G.Additive := etaleAbelianInverseImage_additive.{0,0} _
  apply bound (G.obj F) (coefficientAnnihilator_map G ann) b
  rcases hb with (rfl|h)
  · exact high
  · have eq : b=q+1 := h
    omega

/-- There is no positive ordinary cohomology on a scheme finite over
a separably closed field, for arbitrary abelian sheaves. -/
theorem fourierClosedFinite_positive {K : Type} [Field K] [IsSepClosed K] (f : Z ⟶ Spec (.of K)) [IsFinite f]
    (F : Sheaf Z.smallEtaleTopology Ab) (b : ℕ) : Subsingleton (Sheaf.H.{1} F (b+1)) := by
  let T := (constantSheaf Z.smallEtaleTopology Ab).obj (AddCommGrpCat.of (ULift.{1} ℤ))
  let d := (sheafSections Z.smallEtaleTopology Ab).obj (op (baseObject Z))
  have : d.PreservesEpimorphisms := ⟨fun h _ ↦ (AddCommGrpCat.epi_iff_surjective _).mpr
    (finiteGeometricSections_surjective_univ K f h)⟩
  let term : IsTerminal (baseObject Z) := IsTerminal.ofUniqueHom (fun W ↦ toBase W) (fun _ h ↦ eq_toBase h)
  have : Projective T := (constantSheafAdj Z.smallEtaleTopology Ab term).map_projective _ inferInstance
  exact Abelian.Ext.subsingleton_of_projective T F b

include outside in
/-- In degrees two and higher, deleting any finite geometric closed
boundary on any ambient scheme preserves ordinary cohomology via j_!. -/
theorem fourierFiniteSupport_counitBijective {K : Type} [Field K] [IsSepClosed K]
    (f : Z ⟶ Spec (.of K)) [IsFinite f] (F : Sheaf X.smallEtaleTopology Ab) (b : ℕ) :
    Function.Bijective (Sheaf.H.map ((extensionByZeroAdj.{0,0} j).counit.app F) (b+2)) := by
  apply fourierClosedSupport_counitBijective i j outside F (b+1)
  intro q hq
  rcases hq with (rfl|h)
  · exact fourierClosedFinite_positive f _ b
  · have eq : q=(b+1)+1 := h
    rw [eq]
    exact fourierClosedFinite_positive f _ (b+1)

/-- A nonzero ideal in affine (d+1)-space cuts the dimension to at most d. -/
theorem fourierAffineQuotient_dimension {K : Type} [Field K] (d : ℕ)
    (I : Ideal (MvPolynomial (Fin (d+1)) K)) (nz : I≠⊥) :
    topologicalKrullDim (Spec (.of (MvPolynomial (Fin (d+1)) K ⧸ I))) ≤ d := by
  obtain ⟨r,mem,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  have h := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    (mem_nonZeroDivisors_of_ne_zero ne) (Ideal.Quotient.eq_zero_iff_mem.mpr mem)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field,
    zero_add,Nat.card_eq_fintype_card,Fintype.card_fin,Nat.cast_add_one] at h
  exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans_le (ENat.WithBot.add_le_add_one_right_iff.mp h)

/-- On standard affine (d+1)-space, once the dimension-d bound is known,
the critical group can be tested after extension by zero from any nonempty
open. The closed complement may have arbitrary degree or multiplicity. -/
theorem fourierAffineSpace_denseOpen_counit {K : Type} [Field K] (d m : ℕ)
    (previous : FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin d) K))) m d)
    (j : U ⟶ Spec (.of (MvPolynomial (Fin (d+1)) K))) [IsOpenImmersion j] [Nonempty U]
    (F : Sheaf (Spec (.of (MvPolynomial (Fin (d+1)) K))).smallEtaleTopology Ab)
    (ann : m • 𝟙 F=0) (q : ℕ) (high : d<q) :
    Function.Bijective (Sheaf.H.map ((extensionByZeroAdj.{0,0} j).counit.app F) (q+1)) := by
  let A := MvPolynomial (Fin (d+1)) K
  let Z : Set (PrimeSpectrum A) := (Set.range j)ᶜ
  have closed : IsClosed Z := j.isOpenEmbedding.isOpen_range.isClosed_compl
  obtain ⟨I,_,eq⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_radical_ideal Z).mp closed
  have nz : I ≠ ⊥ := by
    intro bot
    rw [bot,PrimeSpectrum.zeroLocus_bot] at eq
    have all : Z = Set.univ := eq
    exact (show j (Classical.arbitrary U) ∈ Z from all.symm ▸ Set.mem_univ _) ⟨_,rfl⟩
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have complement : Set.range i = (Set.range j)ᶜ := by
    change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) = Z
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,Ideal.mk_ker,eq]
  have : LocallyOfFiniteType (Spec.algebraMap K (A ⧸ I)) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType K (A ⧸ I)))
  exact fourierAffineSupport_counitBijective i j (by change Set.range j = (Set.range i)ᶜ; rw [complement,compl_compl]) (Spec.algebraMap K (A ⧸ I))
    m d (fourierAffineQuotient_dimension d I nz) previous F ann q high

end DimensionGrowth
