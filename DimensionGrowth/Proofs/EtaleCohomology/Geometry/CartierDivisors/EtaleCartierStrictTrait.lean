/-
Portions copyright (c) 2026 The Tau Ceti contributors.
Released under Apache 2.0 license as described in the Tau Ceti LICENSE.
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierPicard
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierPicardOrder
public import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Unramified.LocalStructure
import TauCeti.RingTheory.Unramified.Diagonal
import TauCeti.RingTheory.LocalRing.ResidueField.Ideal
public import TauCeti.CategoryTheory.Sites.Point.InitialElement

/-! The Cartier quotient on the small étale site of a strictly henselian
discrete valuation ring has geometric closed-point stalk ℤ. -/

@[expose] public noncomputable section
open AlgebraicGeometry Scheme CategoryTheory Limits Opposite
namespace DimensionGrowth.EtaleCompactSections
namespace HenselianPoint

/-! The Hensel lifting argument below is adapted from the Tau Ceti
contributors, `RingTheory/Henselian/Etale` and `AlgebraicGeometry/Morphisms/Etale/Henselian`
(Apache 2.0, 2026). -/

open IsLocalRing TauCeti.IsLocalRing Polynomial
section
variable {R S : Type*} [CommRing R] [HenselianLocalRing R] [CommRing S] [Algebra R S]

/-- The surjectivity half of `HenselianLocalRing.comp_bijective` for a standard étale algebra
`R[X]_g ⧸ (f)`: its `R`-points are the roots of `f` at which `g` is a unit, and such a root over the
residue field lifts by Hensel's lemma, because `f'` is a unit there. -/
private theorem comp_surjective_of_isStandardEtale [Algebra.IsStandardEtale R S] :
    Function.Surjective
      ((Algebra.ofId R (ResidueField R)).comp : (S →ₐ[R] R) → S →ₐ[R] ResidueField R) := by
  intro ψ
  obtain ⟨P⟩ := Algebra.IsStandardEtale.nonempty_standardEtalePresentation (R := R) (S := S)
  -- Reduction commutes with evaluating polynomials over `R`.
  have hres (a : R) (p : R[X]) : residue R (aeval a p) = aeval (residue R a) p := by
    rw [← ResidueField.algebraMap_eq, aeval_algebraMap_apply]
  have hy := P.hasMap.map ψ
  obtain ⟨a₀, ha₀⟩ := residue_surjective (ψ P.x)
  obtain ⟨a, ha, haa₀⟩ := HenselianLocalRing.is_henselian P.f P.monic_f a₀
    (by rw [← residue_eq_zero_iff, ← coe_aeval_eq_eval, hres, ha₀]; exact hy.1)
    (by
      rw [← residue_ne_zero_iff_isUnit, ← coe_aeval_eq_eval, hres, ha₀]
      exact hy.isUnit_derivative_f.ne_zero)
  have hra : residue R a = ψ P.x := by
    rw [← ha₀, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact haa₀
  have hP : P.HasMap a := by
    refine ⟨ha, ?_⟩
    rw [← residue_ne_zero_iff_isUnit, hres, hra]
    exact hy.2.ne_zero
  refine ⟨(P.lift a hP).comp P.equivRing.toAlgHom, P.hom_ext ?_⟩
  simp [hra]

/-- Over a Henselian local ring `R`, reduction modulo the maximal ideal is a bijection from the
`R`-points of an étale `R`-algebra `S` to its points over the residue field: every `R`-algebra map
`S → k` lifts uniquely to an `R`-algebra map `S → R`. Compare
`Algebra.FormallyEtale.comp_bijective`, the same statement for square-zero ideals over an
arbitrary base. -/
private theorem comp_bijective [Algebra.Etale R S] :
    Function.Bijective
      ((Algebra.ofId R (ResidueField R)).comp : (S →ₐ[R] R) → S →ₐ[R] ResidueField R) := by
  -- Uniqueness holds for unramified algebras, as the maximal ideal is the Jacobson radical.
  refine ⟨fun φ₁ φ₂ h ↦ TauCeti.Algebra.FormallyUnramified.ext_of_quotient_eq R S
    (maximalIdeal R) (ringJacobson_eq_maximalIdeal R).ge (AlgHom.ext fun s ↦ ?_), fun ψ ↦ ?_⟩
  · simpa [Ideal.Quotient.eq, ← residue_ne_zero_iff_isUnit, sub_eq_zero] using AlgHom.congr_fun h s
  -- Invert some `g ∉ ker ψ` to make `S` standard étale, and extend `ψ` to `S[1/g]`.
  have : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  obtain ⟨g, hg, _⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) (RingHom.ker ψ)
  have hg : IsUnit (ψ g) := isUnit_iff_ne_zero.mpr fun h ↦ hg (RingHom.mem_ker.mpr h)
  let ψ' : Localization.Away g →ₐ[R] ResidueField R :=
    IsLocalization.liftAlgHom (M := .powers g) (f := ψ) fun ⟨_, n, hn⟩ ↦ hn ▸ by
      simpa using hg.pow n
  obtain ⟨φ, hφ⟩ := comp_surjective_of_isStandardEtale ψ'
  refine ⟨φ.comp (IsScalarTower.toAlgHom R S _), AlgHom.ext fun s ↦ ?_⟩
  simpa [ψ'] using AlgHom.congr_fun hφ (algebraMap S _ s)

/-- Every residue-field point `ψ : S →ₐ[R] ResidueField R` of an étale `R`-algebra over a
Henselian local ring `R` lifts to a unique `R`-algebra retraction `φ : S →ₐ[R] R`. -/
@[stacks 04GG "unique lift of a residue field point"]
theorem existsUnique_algHom_comp_eq [Algebra.Etale R S] (ψ : S →ₐ[R] ResidueField R) :
    ∃! φ : S →ₐ[R] R, (Algebra.ofId R (ResidueField R)).comp φ = ψ :=
  comp_bijective.existsUnique ψ


end

section ClosedPoint

variable (R : CommRingCat.{0}) [IsLocalRing R]

/-- The residue-field point of the spectrum of a local ring. -/
noncomputable def localClosedPoint : Spec (.of (ResidueField R)) ⟶ Spec R :=
  Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))

/-- The residue-field point sends the unique point of its source to the closed point. -/
@[simp]
theorem localClosedPoint_apply :
    localClosedPoint R default = closedPoint R :=
  PrimeSpectrum.comap_residue _ _

end ClosedPoint

section Lifting

variable {R : CommRingCat.{0}} [HenselianLocalRing R]

private lemma existsUnique_lift_localClosedPoint_affine {B : CommRingCat.{0}} (f : R ⟶ B)
    [Etale (Spec.map f)] (s : Spec (.of (ResidueField R)) ⟶ Spec B)
    (hs : s ≫ Spec.map f = localClosedPoint R) :
    ∃! g : Spec R ⟶ Spec B, g ≫ Spec.map f = 𝟙 _ ∧ localClosedPoint R ≫ g = s := by
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective s
  have hψ : f ≫ ψ = CommRingCat.ofHom (IsLocalRing.residue R) :=
    Spec.map_injective (by simpa only [Spec.map_comp, localClosedPoint] using hs)
  let : Algebra R B := f.hom.toAlgebra
  have : Algebra.Etale R B := RingHom.etale_algebraMap.1
    ((HasRingHomProperty.Spec_iff (P := @Etale)).1 inferInstance)
  let a : B →ₐ[R] ResidueField R :=
    { toRingHom := ψ.hom
      commutes' := by
        intro r
        exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hψ) r }
  obtain ⟨g, hg, hg_unique⟩ := existsUnique_algHom_comp_eq a
  have hg₁ : f ≫ CommRingCat.ofHom g.toRingHom = 𝟙 R :=
    CommRingCat.hom_ext (RingHom.ext g.commutes)
  have hg₂ : CommRingCat.ofHom g.toRingHom ≫ CommRingCat.ofHom (IsLocalRing.residue R) = ψ :=
    CommRingCat.hom_ext (RingHom.ext (AlgHom.congr_fun hg))
  refine ⟨Spec.map (CommRingCat.ofHom g.toRingHom), ⟨?_, ?_⟩, ?_⟩
  · rw [← Spec.map_comp, hg₁, Spec.map_id]
  · rw [localClosedPoint, ← Spec.map_comp, hg₂]
  rintro t ⟨ht₁, ht₂⟩
  obtain ⟨k, rfl⟩ := Spec.map_surjective t
  have hk₁ : f ≫ k = 𝟙 R := Spec.map_injective (by simpa only [Spec.map_comp, Spec.map_id])
  have hk₂ : k ≫ CommRingCat.ofHom (IsLocalRing.residue R) = ψ :=
    Spec.map_injective (by simpa only [Spec.map_comp, localClosedPoint] using ht₂)
  let b : B →ₐ[R] R :=
    { toRingHom := k.hom
      commutes' := by
        intro r
        exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hk₁) r }
  have hbg := hg_unique b (AlgHom.ext fun r ↦ DFunLike.congr_fun
    (congrArg CommRingCat.Hom.hom hk₂) r)
  exact congrArg (fun h : B →ₐ[R] R ↦ Spec.map (CommRingCat.ofHom h.toRingHom)) hbg

/-- A residue-field point of an étale scheme over a henselian local ring determines a unique
section through that point. -/
theorem existsUnique_lift_localClosedPoint (R : CommRingCat.{0}) [HenselianLocalRing R]
    {U : Scheme.{0}} (f : U ⟶ Spec R) [Etale f]
    (s : Spec (.of (ResidueField R)) ⟶ U) (hs : s ≫ f = localClosedPoint R) :
    ∃! g : Spec R ⟶ U, g ≫ f = 𝟙 _ ∧ localClosedPoint R ≫ g = s := by
  obtain ⟨B, j, _, hj, _⟩ := exists_affine_mem_range_and_range_subset
    (x := s default) (U := ⊤) (by simp)
  have hsRange : Set.range s ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    rwa [Subsingleton.elim x default]
  let s' := IsOpenImmersion.lift j s hsRange
  have hs' : s' ≫ j = s := IsOpenImmersion.lift_fac j s hsRange
  have hEt : Etale (j ≫ f) := inferInstance
  obtain ⟨f', hf'⟩ := Spec.map_surjective (j ≫ f)
  have : Etale (Spec.map f') := hf'.symm ▸ hEt
  have hs'' : s' ≫ Spec.map f' = localClosedPoint R := by
    rw [hf', ← Category.assoc, hs', hs]
  obtain ⟨g, ⟨hg₁, hg₂⟩, hg_unique⟩ := existsUnique_lift_localClosedPoint_affine f' s' hs''
  refine ⟨g ≫ j, ⟨?_, ?_⟩, ?_⟩
  · rwa [Category.assoc, ← hf']
  · rwa [← Category.assoc, hg₂]
  rintro t ⟨ht₁, ht₂⟩
  have htClosed : t (closedPoint R) = s default := by
    simpa only [Scheme.Hom.comp_apply, localClosedPoint_apply] using
      congrArg (fun a : Spec (.of (ResidueField R)) ⟶ U ↦ a default) ht₂
  -- An open subset of a local spectrum containing the closed point is the whole spectrum.
  have htRange : Set.range t ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    apply (IsLocalRing.specializes_closedPoint x).mem_open
      (j.isOpenEmbedding.isOpen_range.preimage t.continuous)
    -- Membership in the open preimage means that the image point lies in the chart.
    change t (closedPoint R) ∈ Set.range j
    rwa [htClosed]
  let t' := IsOpenImmersion.lift j t htRange
  have ht' : t' ≫ j = t := IsOpenImmersion.lift_fac j t htRange
  have ht'₁ : t' ≫ Spec.map f' = 𝟙 _ := by rwa [hf', ← Category.assoc, ht']
  have ht'₂ : localClosedPoint R ≫ t' = s' := by
    rw [← cancel_mono j, Category.assoc, ht', hs', ht₂]
  rw [← ht', hg_unique t' ⟨ht'₁, ht'₂⟩]


end Lifting
end HenselianPoint


set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
local notation "Ab" => AddCommGrpCat.{0}
local notation "B" => baseObject (Spec (.of R))
local notation "Φ" => Scheme.pointSmallEtale (HenselianPoint.localClosedPoint (.of R))

/-- The closed-point geometric stalk on a strict local spectrum is evaluation at the identity neighbourhood. -/
def strictLocalEtaleEvalIso :
    (sheafToPresheaf (Spec (.of R)).smallEtaleTopology Ab) ⋙ (evaluation _ Ab).obj (op B) ≅
      (Φ).sheafFiber := by
  let x : (Φ).fiber.obj B := Over.homMk (HenselianPoint.localClosedPoint (.of R)) (Category.comp_id _)
  have init : IsInitial ((Φ).fiber.elementsMk B x) := by
    apply Functor.Elements.isInitialOfExistsUnique
    intro U s
    obtain ⟨h,⟨hw,hs⟩,uniq⟩ := HenselianPoint.existsUnique_lift_localClosedPoint (.of R) U.hom s.left (by simpa using Over.w s)
    refine ⟨MorphismProperty.Over.homMk h hw, Over.OverMorphism.ext hs, fun v hv ↦ ?_⟩
    apply MorphismProperty.Over.Hom.ext
    exact uniq v.left ⟨MorphismProperty.Over.w v, congrArg Over.Hom.left hv⟩
  exact Functor.isoWhiskerLeft _ ((Φ).presheafFiberIsoOfIsInitial Ab x init) ≪≫
    (Φ).sheafToPresheafCompPresheafFiberIso

def cartierRegularUnitsIso {R₁ R₂ : CommRingCat.{0}} (e : R₁ ≅ R₂) :
    AddCommGrpCat.of (Additive R₁ˣ) ≅ AddCommGrpCat.of (Additive R₂ˣ) :=
  (Units.mapEquiv e.commRingCatIsoToRingEquiv.toMulEquiv).toAdditive.toAddCommGrpIso

variable [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]

/-- At the closed point of a strict trait the actual Cartier cokernel
has one copy of the integers, computed by the normalized order. -/
def etaleCartierStrictTraitStalk :
    (((Φ).sheafFiber (A := Ab)).obj (cokernel (etaleUnitsRestriction (Spec.algebraMap R K)))) ≃+ ℤ := by
  let i := Spec.algebraMap R K
  let f := etaleUnitsRestriction i
  let A := (Φ).sheafFiber (A := Ab)
  let e := strictLocalEtaleEvalIso R
  let p := pullback.snd (𝟙 (Spec (.of R))) i
  have : IsIso p := inferInstanceAs (IsIso (pullback.snd (𝟙 (Spec (.of R))) i))
  let G := etaleUnits (Spec (.of R))
  let T := ((etaleBaseChange i).sheafPushforwardContinuous Ab
    (Spec (.of R)).smallEtaleTopology (Spec (.of K)).smallEtaleTopology).obj (etaleUnits (Spec (.of K)))
  let src : G.obj.obj (op B) ≅ AddCommGrpCat.of (Additive Rˣ) := cartierRegularUnitsIso (Scheme.ΓSpecIso (.of R))
  let tgt : T.obj.obj (op B) ≅ AddCommGrpCat.of (Additive Kˣ) := cartierRegularUnitsIso ((asIso p.appTop).symm ≪≫ Scheme.ΓSpecIso (.of K))
  let u := AddCommGrpCat.ofHom (Units.map (algebraMap R K).toMonoidHom).toAdditive
  have w : f.hom.app (op B) ≫ tgt.hom = src.hom ≫ u := by
    have eq : pullback.fst (𝟙 (Spec (.of R))) i = p ≫ i := by
      simpa only [Category.comp_id] using (pullback.condition (f := 𝟙 (Spec (.of R))) (g := i))
    change regularUnitMap (pullback.fst (𝟙 (Spec (.of R))) i) ≫ _ = _
    rw [eq, regularUnitMap_comp]
    apply AddCommGrpCat.hom_ext
    ext t
    change Additive Γ(Spec (.of R),⊤)ˣ at t
    apply Units.ext
    exact congr($(show i.appTop ≫ p.appTop ≫ (asIso p.appTop).inv ≫ (Scheme.ΓSpecIso (.of K)).hom =
        (Scheme.ΓSpecIso (.of R)).hom ≫ CommRingCat.ofHom (algebraMap R K) by
      simpa only [i, asIso_inv, IsIso.hom_inv_id_assoc] using
        Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap R K))) t.toMul.val)
  have comm : A.map f ≫ (e.symm.app T ≪≫ tgt).hom = (e.symm.app G ≪≫ src).hom ≫ u := by
    have nat : A.map f ≫ e.inv.app T = e.inv.app G ≫ f.hom.app (op B) := e.inv.naturality f
    change A.map f ≫ e.inv.app T ≫ tgt.hom = (e.inv.app G ≫ src.hom) ≫ u
    rw [← Category.assoc, nat, Category.assoc, w, Category.assoc]
  exact ((PreservesCokernel.iso A f ≪≫ cokernel.mapIso _ u _ _ comm ≪≫
    AddCommGrpCat.cokernelIsoQuotient u).addCommGroupIsoToAddEquiv).trans (cartierLocalDivisorEquiv R K)

/-- Global Cartier divisors on the strict trait carry the same normalized integer order. -/
def etaleCartierStrictTraitSections :
    Sheaf.H.{0} (cokernel (etaleUnitsRestriction (Spec.algebraMap R K))) 0 ≃+ ℤ := by
  let D := cokernel (etaleUnitsRestriction (Spec.algebraMap R K))
  have terminal : IsTerminal B :=
    IsTerminal.ofUniqueHom (fun U ↦ toBase U) (fun _ h ↦ eq_toBase h)
  exact (Sheaf.H.equiv₀ D terminal).trans
    (((strictLocalEtaleEvalIso R).app D).addCommGroupIsoToAddEquiv.trans
      (etaleCartierStrictTraitStalk R K))

end DimensionGrowth.EtaleCompactSections
