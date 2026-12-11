/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierCubeCharts
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierBirationalCompactification
import StacksFrontier.AlgebraicGeometry.ChowNoetherian.DenseAffineCover
import StacksFrontier.AlgebraicGeometry.ChowNoetherian.Gluing
import StacksFrontier.AlgebraicGeometry.Morphisms.Closure.SchemeTheoreticallyDense
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! The dense-chart construction of Chow's lemma uses products of projective lines to compactify
affine charts. This gives finite coordinates on a single proper birational modification.

The Stacks Project, Lemma 30.18.1 (Tag 0200). -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

/-- The chart in the schematic image used in the proof of Stacks 0200 works
for each proper coordinate target. -/
private theorem cubeImageChart {X S P Q : Scheme.{0}} (f : X ⟶ S) (q : P ⟶ S) [IsProper q]
    (v : Q ⟶ S) [IsProper v] (U V : X.Opens) (sub : U ≤ V) (a : U.toScheme ⟶ P) [QuasiCompact a]
    (j : V.toScheme ⟶ Q) [IsImmersion j] [QuasiCompact j] (hj : j ≫ v = V.ι ≫ f)
    (r : P ⟶ Q) (hr : r ≫ v = q) (ar : a ≫ r = X.homOfLE sub ≫ j) :
    ∃ (W : Scheme.{0}) (e : W ⟶ a.image) (p : W ⟶ V.toScheme) (s : U.toScheme ⟶ W),
      IsOpenImmersion e ∧ IsProper p ∧ s ≫ e = a.toImage ∧ s ≫ p = X.homOfLE sub ∧
        e ≫ a.imageι ≫ q = p ≫ V.ι ≫ f := by
  have := isSchemeTheoreticallyDominant_toImage_of_quasiCompact a
  have ker : j.imageι.ker ≤ (a.imageι ≫ r).ker := by
    rw [Scheme.Hom.imageι,Scheme.IdealSheafData.ker_subschemeι]
    have cancel : (a.toImage ≫ (a.imageι ≫ r)).ker = (a.imageι ≫ r).ker := by
      rw [Scheme.Hom.ker_comp,a.toImage.ker_eq_bot,Scheme.IdealSheafData.map_bot]
    rw [← cancel,← Category.assoc,a.toImage_imageι,ar]
    exact Scheme.Hom.le_ker_comp _ _
  let g := IsClosedImmersion.lift j.imageι (a.imageι ≫ r) ker
  have gi : g ≫ j.imageι = a.imageι ≫ r := IsClosedImmersion.lift_fac _ _ _
  have gb : g ≫ (j.imageι ≫ v) = a.imageι ≫ q := by rw [← Category.assoc,gi,Category.assoc,hr]
  have : IsProper (g ≫ (j.imageι ≫ v)) := by rw [gb]; infer_instance
  have : IsProper g := IsProper.of_comp g (j.imageι ≫ v)
  have sq : a.toImage ≫ g = X.homOfLE sub ≫ j.toImage := by
    apply (cancel_mono j.imageι).mp
    rw [Category.assoc,gi,← Category.assoc,a.toImage_imageι,Category.assoc,j.toImage_imageι,ar]
  refine ⟨pullback g j.toImage,pullback.fst _ _,pullback.snd _ _,pullback.lift _ _ sq,inferInstance,inferInstance,
    pullback.lift_fst _ _ _,pullback.lift_snd _ _ _,?_⟩
  rw [← gb,pullback.condition_assoc,Scheme.Hom.toImage_imageι_assoc,hj]

/-- Every integral proper scheme over a field has a proper birational modification
finite over a product of projective lines, possibly with more factors than its dimension. -/
theorem fourierCubeModification_exists (K : Type) [Field K] : FourierCubeModification K := by
  classical
  intro X _ p _
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := {}
  obtain ⟨F,U,hAffine,cover,sub,dense⟩ := exists_finite_dense_affine_open_cover (X := X)
  have : Nonempty U := dense.nonempty.to_subtype
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  have : TopologicalSpace.NoetherianSpace U := U.isOpenEmbedding.isInducing.noetherianSpace
  let I := {V : X.Opens // V ∈ F}
  have : Nonempty I := by obtain ⟨V,hV,_⟩ := cover (genericPoint X); exact ⟨⟨V,hV⟩⟩
  have charts (t : I) : ∃ (d : ℕ) (j : t.val.toScheme ⟶ (fourierGluedCube K d).Xbar),
      IsImmersion j ∧ j ≫ (fourierGluedCube K d).p = t.val.ι ≫ p := by
    have : IsAffine t.val.toScheme := hAffine t.val t.property
    exact fourierAffine_cubeImmersion K (t.val.ι ≫ p)
  choose d j hj hbase using charts
  have hjI : ∀ t, IsImmersion (j t) := hj
  let m (t : I) := X.homOfLE (sub t.val t.property) ≫ j t
  have mb (t : I) : m t ≫ (fourierGluedCube K (d t)).p = U.ι ≫ p := by
    rw [show m t = _ ≫ j t from rfl,Category.assoc,hbase,Scheme.homOfLE_ι_assoc]
  obtain ⟨n,a,_,hr⟩ := fourierGluedCube_simultaneous K (U.ι ≫ p) d m mb F.attach.toList
  let q := (fourierGluedCube K n).p
  have projs (t : I) := hr t (Finset.mem_toList.mpr (F.mem_attach t))
  choose r rb ar using projs
  have : IsImmersion a := by
    let t := Classical.arbitrary I
    have : IsImmersion (a ≫ r t) := by rw [ar]; exact inferInstanceAs (IsImmersion (X.homOfLE _ ≫ j t))
    exact IsImmersion.of_comp a (r t)
  have : QuasiCompact a := quasiCompact_of_noetherianSpace_source a
  have : IsIntegral a.image := inferInstance
  have : IsSchemeTheoreticallyDominant a.toImage := isSchemeTheoreticallyDominant_toImage_of_quasiCompact a
  have localChart (t : I) := by
    have : TopologicalSpace.NoetherianSpace t.val := t.val.isOpenEmbedding.isInducing.noetherianSpace
    have : QuasiCompact (j t) := quasiCompact_of_noetherianSpace_source _
    exact cubeImageChart p q (fourierGluedCube K (d t)).p U t.val (sub t.val t.property) a (j t) (hbase t) (r t) (rb t) (ar t)
  choose W k f s hk hf sk sf kbase using localChart
  have hkI : ∀ t, IsOpenImmersion (k t) := hk
  have hfI : ∀ t, IsProper (f t) := hf
  obtain ⟨Y,i,π,t,oi,proper,base,_,tπ,iso⟩ := exists_modification_of_dense_charts p (a.imageι ≫ q) U a.toImage
    (fun t : I ↦ t.val) (fun x ↦ by obtain ⟨V,hV,hx⟩ := cover x; exact ⟨⟨V,hV⟩,hx⟩)
    (fun t ↦ sub t.val t.property) W k f s sk sf kbase
  have : Nonempty Y := Nonempty.map t inferInstance
  have : IsIntegral Y := isIntegral_of_isOpenImmersion i
  let h := i ≫ a.imageι
  have compat : h ≫ q = π ≫ p := (Category.assoc _ _ _).trans base
  have : IsProper (h ≫ q) := compat.symm ▸ (inferInstanceAs (IsProper (π ≫ p)))
  have : IsProper h := IsProper.of_comp h q
  have bir : IsBirational π := by
    apply isBirational_of_isIso_morphismRestrict π U iso
    · intro y hy
      rw [genericPoints_eq_singleton,Set.mem_singleton_iff] at hy
      obtain ⟨w⟩ := ‹Nonempty U›
      have hit : ((π ⁻¹ᵁ U : Y.Opens) : Set Y).Nonempty := ⟨t w,(congrArg (fun f : U.toScheme ⟶ X ↦ f w ∈ U) tπ).mpr w.property⟩
      exact hy ▸ ((genericPoint_spec Y).mem_open_set_iff (π ⁻¹ᵁ U).isOpen).mpr (by simpa using hit)
    · intro x hx
      rw [genericPoints_eq_singleton,Set.mem_singleton_iff] at hx
      exact hx ▸ ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using dense.nonempty)
  have : LocallyQuasiFinite h := inferInstanceAs (LocallyQuasiFinite (i ≫ a.imageι))
  exact ⟨Y,‹_›,π,proper,bir,n,h,IsFinite.of_isProper_of_locallyQuasiFinite h,compat⟩

open EtaleBaseChange
local notation "M" => ModuleCat.{0} (ZMod 2)
local notation "N" => ModuleCat.of (ZMod 2) (ZMod 2)
local notation:max "L" X:arg => (constantSheaf (Scheme.smallEtaleTopology X) M).obj (N)

/-- The top ordinary étale cohomology of a positive-dimensional irreducible
proper scheme over an algebraically closed field of characteristic different from two. -/
theorem fourierIrreducibleProper_binaryTop {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    {X : Scheme.{0}} [IrreducibleSpace X] (p : X ⟶ Spec (.of K)) [IsProper p]
    (e : ℕ) (dim : topologicalKrullDim X = (e+1 : ℕ)) :
    Nonempty (fourierOrdinaryConstantBinary X (2*(e+1)) ≃+ ZMod 2) := by
  let i := X.reductionι
  have : UniversalHomeomorphism i := inferInstanceAs (UniversalHomeomorphism X.nilradical.subschemeι)
  have dimR := (Scheme.isHomeomorph_reductionι X).topologicalKrullDim_eq.trans dim
  obtain ⟨top⟩ := fourierProper_top_of_cubeModification (fourierCubeModification_exists K) (i ≫ p) e dimR
  let H := sheafCompose X.reduction.smallEtaleTopology (forget₂ M AddCommGrpCat.{0}) ⋙
    Sheaf.functorH.{0} X.reduction.smallEtaleTopology (2*(e+1))
  exact ⟨(fourierModuleCohomologyUniversalHomeomorphism i (L X) _).trans
    ((H.mapIso (arithmeticPullbackConstant M i (N))).addCommGroupIsoToAddEquiv.trans top)⟩

/-- The perverse Fourier input implies the support estimate on the same geometric realization. -/
theorem geometricRanks_fourierSupport_of_perverseFourier (E : EtaleData) (ι : EllipticArtinSchreier.Coeff →+* ℂ)
    (fourier : Claim.perverseFourierInput (E.withGeometricRanks ι)) :
    Claim.fourierSupport (E.withGeometricRanks ι) :=
  geometricRanks_fourierSupport_of_cubeModification E ι fourier (fun k _ _ _ ↦ fourierCubeModification_exists (Alg k))

end DimensionGrowth
