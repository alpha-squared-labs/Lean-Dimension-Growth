/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtalePunctureCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactSectionVanishing
public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
public import TauCeti.CategoryTheory.Sites.ComparableTopologies
public import TauCeti.CategoryTheory.Sites.Over.Basic
public import TauCeti.RingTheory.Etale.AdjoinRoot
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-! The Kummer sequence on the same small étale site used for the curve
cohomology. Its boundary measures the degree class modulo the exponent
on a complete curve. All cohomology groups here are actual sheaf Ext. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial
namespace DimensionGrowth.EtaleCompactSections

variable (S : Scheme.{0})
local notation "J" => S.smallEtaleTopology
set_option quotPrecheck false in
local notation "Ab" => AddCommGrpCat.{0}

theorem smallEtaleUnitsContinuous :
    (Scheme.Etale.forget S).IsContinuous J (Scheme.fpqcTopology.over S) := by
  have : RepresentablyFlat (Scheme.Etale.forget S) := flat_of_preservesFiniteLimits _
  have : (Scheme.Etale.forget S).IsContinuous J (Scheme.etaleTopology.over S) := by
    rw [Functor.isContinuous_iff_coverPreserving]
    have : MorphismProperty.IsStableUnderComposition (@Etale : MorphismProperty Scheme.{0}) :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    exact @Functor.coverPreserving_restrictedTopology _ _ _ _ (Scheme.Etale.forget S) _
      (Scheme.locallyCoverDense_of_le (P := @Etale) (Q := @Etale) S le_rfl) _ _
  have : (𝟭 (Over S)).IsContinuous (Scheme.etaleTopology.over S) (Scheme.fpqcTopology.over S) :=
    TauCeti.CategoryTheory.isContinuous_id_of_le (GrothendieckTopology.over_mono
      (Scheme.etaleTopology_le_proetaleTopology.trans Scheme.proetaleTopology_le_fpqcTopology) S)
  exact Functor.isContinuous_comp (Scheme.Etale.forget S) (𝟭 (Over S)) J
    (Scheme.etaleTopology.over S) (Scheme.fpqcTopology.over S)

attribute [local instance] smallEtaleUnitsContinuous
abbrev restrictUnits := (Scheme.Etale.forget S).sheafPushforwardContinuous Ab J (Scheme.fpqcTopology.over S)

abbrev etaleUnits := (restrictUnits S).obj (Scheme.Gm S)
abbrev etaleRoots (n : ℕ) := (restrictUnits S).obj (Scheme.mu S n)

abbrev smallKummerComplex (n : ℕ) : ShortComplex (Sheaf J Ab) :=
  (ShortComplex.mk (Scheme.muToGm S n) (Scheme.powHom S n) (Scheme.muToGm_comp_powHom S n)).map (restrictUnits S)

/-- Affine lifting, with both the lift of a specified point of the
base and an actual root of the restricted unit on the same object. -/
private theorem affineEtaleRoot {R : CommRingCat.{0}} (x : Spec R) (n : ℕ) (pos : 0 < n)
    (invertible : IsUnit (n : R)) (a : Γ(Spec R, ⊤)ˣ) :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ Spec R) (_ : Etale f) (y : Y) (v : Γ(Y, ⊤)ˣ),
      f y = x ∧ v ^ n = Units.map f.appTop.hom.toMonoidHom a := by
  let t := Units.map (Scheme.ΓSpecIso R).hom.hom.toMonoidHom a
  let P : R[X] := X^n - C (t:R)
  let A := AdjoinRoot P
  let i := CommRingCat.ofHom (algebraMap R A)
  let f := Spec.map i
  have monic : P.Monic := monic_X_pow_sub_C _ pos.ne'
  have et : Etale f := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr (monic.etale_adjoinRoot_iff.mpr (separable_X_pow_sub_C_unit t invertible)))
  have : Nontrivial R := PrimeSpectrum.nontrivial x
  have deg : P.natDegree = n := natDegree_X_pow_sub_C _
  have : FaithfulSMul R A := AdjoinRoot.faithfulSMul_of_monic_of_degree_pos monic
    (natDegree_pos_iff_degree_pos.mp (deg.symm ▸ pos))
  have : Module.Finite R A := monic.finite_adjoinRoot
  obtain ⟨y,hy⟩ := Algebra.IsIntegral.comap_surjective R A x
  have root : AdjoinRoot.root P ^ n = algebraMap R A (t:R) := by
    change AdjoinRoot.root P ^ n = AdjoinRoot.of P (t:R)
    have h := AdjoinRoot.eval₂_root P
    simpa only [P, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] using h
  have u : IsUnit (AdjoinRoot.root P) := (isUnit_pow_iff pos.ne').mp (root ▸ t.isUnit.map (algebraMap R A))
  refine ⟨_,f,et,y,Units.map (Scheme.ΓSpecIso (.of A)).inv.hom.toMonoidHom u.unit,hy,Units.ext ?_⟩
  simp only [Units.val_pow_eq_pow_val,Units.coe_map,RingHom.toMonoidHom_eq_coe,MonoidHom.coe_ofClass,
    IsUnit.unit_spec,← map_pow,root]
  exact (congr($(Scheme.ΓSpecIso_inv_naturality i) (t:R))).trans
    (congrArg f.appTop (Iso.hom_inv_id_apply (Scheme.ΓSpecIso R) (a:_)))

theorem smallKummer_shortExact (n : ℕ) (pos : 0 < n) (invertible : IsUnit (n : Γ(S, ⊤))) :
    (smallKummerComplex S n).ShortExact := by
  let E := smallKummerComplex S n
  have sur : Sheaf.IsLocallySurjective E.g := by
    constructor
    intro U a
    change Additive Γ(U.left, ⊤)ˣ at a
    apply (covering_iff _).mpr
    intro x
    obtain ⟨i,b,hb⟩ := U.left.affineOpenCover.openCover.exists_eq x
    let j := U.left.affineOpenCover.f i
    have : IsOpenImmersion j := Scheme.AffineOpenCover.instIsOpenImmersionF _ i
    let a' := Units.map j.appTop.hom.toMonoidHom a.toMul
    have hn : IsUnit (n : U.left.affineOpenCover.X i) := by
      simpa using invertible.map (((j ≫ U.hom).appTop ≫ (Scheme.ΓSpecIso _).hom).hom)
    obtain ⟨Y,f,et,y,v,hy,hv⟩ := affineEtaleRoot b n pos hn a'
    let W := Scheme.Etale.mk ((f ≫ j) ≫ U.hom)
    let g : W ⟶ U := MorphismProperty.Over.homMk (f ≫ j) rfl
    refine ⟨W,g,y,⟨Additive.ofMul v,?_⟩,?_⟩
    · change (Scheme.powHom S n).hom.app (op ((Scheme.Etale.forget S).obj W)) (Additive.ofMul v) =
        (Scheme.Gm S).obj.map ((Scheme.Etale.forget S).map g).op a
      refine (Scheme.powHom_app_apply S n ((Scheme.Etale.forget S).obj W) (Additive.ofMul v)).trans
        (Eq.trans ?_ (Scheme.Gm_map_apply S ((Scheme.Etale.forget S).map g) a).symm)
      change Additive.ofMul (v ^ n) = Additive.ofMul (Units.map (f ≫ j).appTop.hom.toMonoidHom a.toMul)
      rw [hv]
      apply congrArg Additive.ofMul
      apply Units.ext
      exact (congr($(Scheme.Hom.comp_appTop f j) (a.toMul : Γ(U.left,⊤)))).symm
    · change j (f y) = x
      rw [hy]
      exact hb
  have fork : IsLimit (KernelFork.ofι E.f E.zero) :=
    KernelFork.mapIsLimit _ (Scheme.isLimitMuKernelFork S n) (restrictUnits S)
  have : Mono E.f := mono_of_isLimit_fork fork
  have : Epi E.g := (Sheaf.isLocallySurjective_iff_epi' (φ := E.g)).mp sur
  exact ⟨E.exact_of_f_is_kernel fork⟩

/-- The sheaf power map is multiplication by the integer exponent in
the abelian category, also on disconnected test schemes. -/
theorem smallKummer_powHom (n : ℕ) : (smallKummerComplex S n).g = n • 𝟙 (etaleUnits S) := by
  apply Sheaf.hom_ext
  ext U a
  exact Scheme.powHom_app_apply S n ((Scheme.Etale.forget S).obj U.unop) a

theorem smallKummer_power_cohomology (n j : ℕ) (x : Sheaf.H.{0} (etaleUnits S) j) :
    Sheaf.H.map (smallKummerComplex S n).g j x = n • x := by
  have eq := (Sheaf.functorH.{0} J j).map_nsmul (f := 𝟙 (etaleUnits S)) (n := n)
  rw [(Sheaf.functorH.{0} J j).map_id] at eq
  rw [smallKummer_powHom]
  exact ConcreteCategory.congr_hom eq x

variable (n : ℕ) (pos : 0 < n) (invertible : IsUnit (n : Γ(S, ⊤)))
local notation "short" => smallKummer_shortExact S n pos invertible
local notation "G" => etaleUnits S

/-- Exact kernel of the Kummer connecting homomorphism on the whole
small étale site. -/
theorem smallKummer_boundary_zero_iff (j : ℕ) (x : Sheaf.H.{0} G j) :
    Sheaf.H.δ short j (j+1) rfl x = 0 ↔ ∃ y, n • y = x := by
  have h := (ShortComplex.ab_exact_iff_function_exact _).mp
    (Sheaf.H.longSequence_exact₃' short j (j+1) rfl)
  have hx : Sheaf.H.δ short j (j+1) rfl x = 0 ↔
      ∃ y, Sheaf.H.map (smallKummerComplex S n).g j y = x := h x
  exact hx.trans (exists_congr fun y ↦ (smallKummer_power_cohomology S n j y).congr_left)

private theorem boundary_onto_of_no_kernel {E : ShortComplex (Sheaf J Ab)} (h : E.ShortExact)
    (detect : ∀ b : Sheaf.H.{0} E.X₂ 2, Sheaf.H.map E.g 2 b = 0 → b = 0) :
    Function.Surjective (Sheaf.H.δ h 1 2 rfl) := by
  intro x
  have ex := (ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₂' h 2)
  exact Sheaf.H.longSequence_exact₁ h x
    (detect _ ((ex (Sheaf.H.map E.f 2 x)).mpr ⟨x,rfl⟩)) rfl

/-- If the cohomological Brauer group has no n-torsion, every top
Kummer class lifts from degree one of the multiplicative group. -/
theorem smallKummer_boundary_surjective
    (brauer : ∀ b : Sheaf.H.{0} G 2, n • b = 0 → b = 0) :
    Function.Surjective (Sheaf.H.δ short 1 2 rfl) := by
  exact boundary_onto_of_no_kernel S short
    (fun b hb ↦ brauer b ((smallKummer_power_cohomology S n 2 b).symm.trans hb))

/-- A surjective homomorphism whose kernel consists of the n-fold
multiples factors as an isomorphism out of reduction modulo n. -/
def quotientMultiplesEquiv {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (r : ℕ) (f : M →+ N) (onto : Function.Surjective f)
    (zero : ∀ x, f x = 0 ↔ ∃ y, r • y = x) :
    (M ⧸ (nsmulAddMonoidHom (α := M) r).range) ≃+ N :=
  QuotientAddGroup.liftEquiv _ onto (AddSubgroup.ext fun x ↦ (zero x).symm)

/-- Quotient form of the Kummer calculation, with only the
cohomological Brauer torsion as input. -/
def smallKummer_topEquiv
    (brauer : ∀ b : Sheaf.H.{0} G 2, n • b = 0 → b = 0) :
    (Sheaf.H.{0} G 1 ⧸ (nsmulAddMonoidHom (α := Sheaf.H.{0} G 1) n).range) ≃+
      Sheaf.H.{0} (etaleRoots S n) 2 := by
  exact quotientMultiplesEquiv n (Sheaf.H.δ short 1 2 rfl)
    (smallKummer_boundary_surjective S n pos invertible brauer) (smallKummer_boundary_zero_iff S n pos invertible 1)

end DimensionGrowth.EtaleCompactSections
