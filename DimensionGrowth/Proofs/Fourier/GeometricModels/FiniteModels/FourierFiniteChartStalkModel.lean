/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericJumpHypersurface
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericFiniteEtaleModel
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierLisseStratification

/-! Finite radicial–étale families on an arbitrary principal open of an
integral closed parameter scheme. The actual residual signed direct image
realizes the common degree-zero rank. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.EtaleCohomology
open scoped ZeroObject
namespace DimensionGrowth.Fourier.FiniteParameterChart
open EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
section Points
variable {K : Type} [Field K] {p : ℕ} (I : Ideal (Poly K p)) (D : Poly K p)
local notation "P" => Poly K p
local notation "Q" => P ⧸ I
local notation "Loc" => Localization.Away (Ideal.Quotient.mk I D)

/-- Geometric points of the principal open of the closed component. -/
def points : Set (Vec K p) := zeroLocus K I ∩ {z | eval z D ≠ 0}

def inclusion : Spec (.of (Loc)) ⟶ Spec (.of (P)) :=
  Spec.algebraMap (Q) (Loc) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))

private theorem immersion : IsImmersion (inclusion I D) := by
  let : IsOpenImmersion (Spec.algebraMap (Q) (Loc)) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R:=.of (Q)) _
  let : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  unfold inclusion
  infer_instance

/-- Evaluation at a geometric point in this chart. -/
def evaluation (z : points I D) : (Loc) →+* K :=
  IsLocalization.Away.lift (S:=(Loc)) (Ideal.Quotient.mk I D)
    (g:=Ideal.Quotient.lift I (eval z.val) (fun f hf ↦ z.property.1 f hf))
    (isUnit_iff_ne_zero.mpr z.property.2)

private theorem coordinates (z : points I D) :
    Spec.map (CommRingCat.ofHom (evaluation I D z)) ≫ inclusion I D =
      Spec.map (CommRingCat.ofHom (eval z.val)) := by
  unfold inclusion
  rw [← Category.assoc,Spec.algebraMap,←Spec.map_comp,←Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext fun f ↦ IsLocalization.Away.lift_eq (S:=(Loc)) (g:=Ideal.Quotient.lift I
    (eval z.val) (fun f hf ↦ z.property.1 f hf)) _ (isUnit_iff_ne_zero.mpr z.property.2) (Ideal.Quotient.mk I f)

private theorem image (z : Vec K p) (t : Spec (.of K) ⟶ Spec (.of (Loc)))
    (eq : t ≫ inclusion I D = Spec.map (CommRingCat.ofHom (eval z))) : z ∈ points I D := by
  have rep := congrArg (fun h ↦ (Spec.preimage h).hom) eq
  rw [inclusion,Spec.algebraMap, Spec.preimage_comp,Spec.preimage_comp,Spec.preimage_map,Spec.preimage_map,Spec.preimage_map] at rep
  have val (f : P) : (Spec.preimage t).hom (algebraMap (Q) (Loc) (Ideal.Quotient.mk I f)) = eval z f :=
    DFunLike.congr_fun rep f
  refine ⟨fun f hf ↦ ?_,?_⟩
  · change eval z f = 0
    rw [←val,Ideal.Quotient.eq_zero_iff_mem.mpr hf,map_zero,map_zero]
  · change eval z D ≠ 0
    rw [←val]
    exact isUnit_iff_ne_zero.mp ((IsLocalization.Away.algebraMap_isUnit (S:=(Loc)) _).map _)

end Points

variable {k : Type} [Field k] [Fintype k] {p n b : ℕ}
variable (I : Ideal (Poly (Alg k) p)) [I.IsPrime] (D : Poly (Alg k) p)
local notation "P₀" => Poly (Alg k) p
local notation "Q₀" => (P₀) ⧸ I
local notation "S₀" => Localization.Away (Ideal.Quotient.mk I D)
local notation "Y₀" => Spec (.of (S₀))
variable (A : Type) [CommRing A] [Nontrivial A] [Algebra k A] [Algebra (Localization.Away (Ideal.Quotient.mk I D)) A]
local notation "X₀" => Spec (.of A)
local notation "π₀" => Spec.algebraMap (S₀) A

omit [Fintype k] [I.IsPrime] in
/-- A bounded presentation of the component and the degree of its cut
control the complexity of the chart itself. -/
theorem points_complexity {c d : ℕ} (cc : complexity (zeroLocus (Alg k) I) c) (degree : D.totalDegree ≤ d) :
    complexity (points I D) (c+(p+(d+1)+1)+c*(p+(d+1)+1)) :=
  cc.inter (principalCut_complexity D degree)

omit [Fintype k] in
/-- The complement of the chart lowers dimension strictly on the component. -/
theorem points_dimension {e : ℕ} (dim : affineDim (zeroLocus (Alg k) I) = e) (nz : D ∉ I) :
    dimAtMost (zeroLocus (Alg k) I \ points I D) ((e:ℤ)-1) := by
  have eqI := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K:=Alg k) I
  have : (vanishingIdeal (Alg k) (zeroLocus (Alg k) I)).IsPrime := by rw [eqI]; infer_instance
  refine principalCut_dimension _ dim (show D ∉ vanishingIdeal (Alg k) (zeroLocus (Alg k) I) from eqI.symm ▸ nz)
    Set.sdiff_subset (fun z hz ↦ ?_)
  exact not_ne_iff.mp (fun hd ↦ hz.2 ⟨hz.1,hd⟩)

/-- On this chart, algebra points of the source are the lifts of the
specified geometric point of the parameter scheme. The presentation may
have arbitrarily many fibre coordinates and may be generically inseparable. -/
def algebraPoints (z : points I D) : Type :=
  letI : Algebra (S₀) (Alg k) := (evaluation I D z).toAlgebra
  A →ₐ[(S₀)] Alg k

/-- Evaluate either phase function at a lift. -/
def read (z : points I D) (x : algebraPoints I D A z) (f : A) : Alg k :=
  letI : Algebra (S₀) (Alg k) := (evaluation I D z).toAlgebra
  (show A →ₐ[(S₀)] Alg k from x) f

private def liftsEquiv (z : points I D) :
    {g : Spec (.of (Alg k)) ⟶ (X₀) // g ≫ (π₀) = Spec.map (CommRingCat.ofHom (evaluation I D z))} ≃
      algebraPoints I D A z := by
  letI : Algebra (S₀) (Alg k) := (evaluation I D z).toAlgebra
  exact Spec.homEquivAlgHom (R:=(S₀)) (A:=A) (B:=Alg k)

/-- The degree-zero residual signed sheaf on any such chart gives the
original connected stalk-model conclusion under the seed's lissity
predicate. The geometric inputs are the algebraic chart factorization
and its algebra points, with no separability or monogenicity assumption
on the source algebra over the parameter ring. -/
theorem signedStalkModel (nz : D ∉ I) [IsFinite (π₀)] {T : Scheme.{0}}
    (rad : (X₀) ⟶ T) [UniversalHomeomorphism rad] (etalePart : T ⟶ (Y₀))
    [IsFinite etalePart] [Etale etalePart] (fac : (π₀) = rad ≫ etalePart)
    (phase : Phase k p n) (size : phase.bounded b) (odd : ringChar k ≠ 2)
    (r u : A) (unit : IsUnit u)
    (chart : ∀ z : points I D, ∃ e : algebraPoints I D A z ≃ phase.domain z.val,
      ∀ t, read I D A z t r = phase.value z.val (e t).val ∧ read I D A z t u = phase.unit z.val (e t).val ∧
        ∀ a : k, read I D A z t (algebraMap k A a) = algebraMap k (Alg k) a)
     (base : EtaleData) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (seedLisse : (base.withGeometricRanks ι).lisse phase ψ 0 (points I D)) :
    Nonempty (LisseStalkModel (base.withGeometricRanks ι) phase ψ 0 (points I D)) := by
  let : IsDomain (S₀) := Localization.Away.isDomain (fun h ↦ nz (Ideal.Quotient.eq_zero_iff_mem.mp h))
  let : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  let c := Katz.finiteCharacterResidue ι ψ
  let B := BigEtaleSite.ofSet ({(X₀), (Y₀)} : Set Scheme.{0})
  have hx : B.Contains (X₀) := BigEtaleSite.contains_ofSet _ (by simp)
  have hy : B.Contains (Y₀) := BigEtaleSite.contains_ofSet _ (by simp)
  let π : B.obj _ hx ⟶ B.obj _ hy := ObjectProperty.homMk (π₀)
  let : IsFinite (B.inclusion.map π) := inferInstanceAs (IsFinite (π₀))
  have two : IsUnit (2:A) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)).map (algebraMap k A)
  let et := (KummerSign.cover_finiteEtale u unit two).1
  have prop := residualSignedModel_comparison u et r B hx π ι ψ c unit odd rad etalePart fac base phase size
  refine ⟨{
    site := B
    X := B.obj _ hy
    connected := PreirreducibleSpace.preconnectedSpace (PrimeSpectrum (S₀))
    j := inclusion I D
    immersion := immersion I D
    point := fun z ↦ Spec.map (CommRingCat.ofHom (evaluation I D z))
    coordinates := coordinates I D
    image := fun t z ↦ image I D z t
    Λ := c.S
    F := (B.smallPushforward π (ModuleCat.{1} c.S)).obj ((SmallEtale.sheafEquiv B (X₀) hx (ModuleCat.{1} c.S)).inverse.obj (finiteEtaleSignedCoefficient c.reduction u et r c.character))
    locallyConstant := ?_
    lissity := seedLisse
    comparison := ?_ }⟩
  · constructor
    intro W
    obtain ⟨J,V,v,cov,triv⟩ := prop.1 W
    exact ⟨J,V,v,cov,fun j ↦ (triv j).elim fun M ⟨_,⟨e⟩⟩ ↦ ⟨⟨M,⟨e⟩⟩⟩⟩
  · intro z
    exact prop.2 z.val _ ((liftsEquiv I D A z).trans (chart z).choose)

/-- For a graph with a single moving point, the phase and unit are
arbitrary regular functions on the principal parameter chart. The source
is the chart itself, so the actual coefficient is a lisse signed line. -/
theorem graph_signedStalkModel (nz : D ∉ I)
    (phase : Phase k p n) (size : phase.bounded b) (odd : ringChar k ≠ 2)
    (v : points I D → Vec (Alg k) n) (domain : ∀ z : points I D, phase.domain z.val = {v z})
    (r u : S₀) (unit : IsUnit u)
    (values : ∀ z : points I D, evaluation I D z r = phase.value z.val (v z) ∧
      evaluation I D z u = phase.unit z.val (v z))
    (base : EtaleData) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (seedLisse : (base.withGeometricRanks ι).lisse phase ψ 0 (points I D)) :
    Nonempty (LisseStalkModel (base.withGeometricRanks ι) phase ψ 0 (points I D)) := by
  let : IsDomain (S₀) := Localization.Away.isDomain (fun h ↦ nz (Ideal.Quotient.eq_zero_iff_mem.mp h))
  let m : k →+* S₀ := (((algebraMap (Q₀) (S₀)).comp (Ideal.Quotient.mk I)).comp MvPolynomial.C).comp (algebraMap k (Alg k))
  let : Algebra k (S₀) := m.toAlgebra
  have identity : Spec.algebraMap (S₀) (S₀) = 𝟙 (Y₀) := by rw [Spec.algebraMap]; exact Spec.map_id _
  let : IsFinite (Spec.algebraMap (S₀) (S₀)) := identity ▸ inferInstanceAs (IsFinite (𝟙 (Y₀)))
  let : UniversalHomeomorphism (𝟙 (Y₀)) := universalHomeomorphism_of_isIso _
  refine signedStalkModel I D (S₀) nz (𝟙 (Y₀)) (𝟙 (Y₀)) (by simpa only [Category.id_comp] using identity)
    phase size odd r u unit ?_ base ι ψ seedLisse
  intro z
  let : Algebra (S₀) (Alg k) := (evaluation I D z).toAlgebra
  let toPoint : algebraPoints I D (S₀) z := Algebra.ofId (S₀) (Alg k)
  have unique (f : algebraPoints I D (S₀) z) (a : S₀) : read I D (S₀) z f a = evaluation I D z a :=
    (show (show S₀ →ₐ[(S₀)] Alg k from f) (algebraMap (S₀) (S₀) a) = algebraMap (S₀) (Alg k) a from f.commutes a)
  let e : algebraPoints I D (S₀) z ≃ phase.domain z.val := {
    toFun := fun _ ↦ ⟨v z,by rw [domain];rfl⟩
    invFun := fun _ ↦ toPoint
    left_inv := fun f ↦ AlgHom.ext (fun a ↦ (unique toPoint a).trans (unique f a).symm)
    right_inv := fun x ↦ Subtype.ext (((Set.ext_iff.mp (domain z) x.val).mp x.property).symm) }
  refine ⟨e,fun f ↦ ⟨(unique f r).trans (values z).1,(unique f u).trans (values z).2,fun a ↦ (unique f _).trans ?_⟩⟩
  change evaluation I D z ((algebraMap (Q₀) (S₀)) (Ideal.Quotient.mk I (MvPolynomial.C (algebraMap k (Alg k) a)))) = _
  rw [evaluation,IsLocalization.Away.lift_eq]
  exact eval_C _

/-- Every positive-degree ordinary sheaf on the finite chart is the zero
model. Its stalks agree with the shared compact ranks for any finite
geometric fibres, even when their cardinalities vary on the chart. -/
theorem positiveStalkModel (nz : D ∉ I) (phase : Phase k p n) (size : phase.bounded b)
    (odd : ringChar k ≠ 2) (finite : ∀ z : points I D, (phase.domain z.val).Finite) (i : ℕ)
    (base : EtaleData) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (seedLisse : (base.withGeometricRanks ι).lisse phase ψ (i+1) (points I D)) :
    Nonempty (LisseStalkModel (base.withGeometricRanks ι) phase ψ (i+1) (points I D)) := by
  let : IsDomain (S₀) := Localization.Away.isDomain (fun h ↦ nz (Ideal.Quotient.eq_zero_iff_mem.mp h))
  let : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  let c := Katz.finiteCharacterResidue ι ψ
  let B := BigEtaleSite.ofSet ({(Y₀)} : Set Scheme.{0})
  have hy : B.Contains (Y₀) := BigEtaleSite.contains_ofSet _ (by simp)
  let Y := B.obj _ hy
  let J := SmallEtale.topology B Y.obj Y.property
  let M := ModuleCat.{1} c.S
  let : HasLimitsOfSize.{0,0} M := hasLimitsOfSizeOfUnivLE _
  let : HasColimitsOfSize.{0,0} M := hasColimitsOfSizeOfUnivLE _
  let : ∀ U, HasWeakSheafify (J.over U) M := SmallEtale.hasWeakSheafify_over_moduleCat.{0,0,0} B c.S Y
  let : HasSheafify J M := SmallEtale.hasSheafify_moduleCat.{0,0,0} B Y c.S
  have con := Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_zero.{0,1,1,0} J c.S
  refine ⟨{
    site := B
    X := Y
    connected := PreirreducibleSpace.preconnectedSpace (PrimeSpectrum (S₀))
    j := inclusion I D
    immersion := immersion I D
    point := fun z ↦ Spec.map (CommRingCat.ofHom (evaluation I D z))
    coordinates := coordinates I D
    image := fun t z ↦ image I D z t
    Λ := c.S
    F := 0
    locallyConstant := ?_
    lissity := seedLisse
    comparison := ?_ }⟩
  · constructor
    intro W
    obtain ⟨J,V,v,cov,triv⟩ := con W
    exact ⟨J,V,v,cov,fun j ↦ (triv j).elim fun N ⟨_,⟨e⟩⟩ ↦ ⟨⟨N,⟨e⟩⟩⟩⟩
  · intro z
    rw [geometricRanks_finiteFibre_positive base ι phase size z.val (finite z) odd ψ i]
    let y : GeometricPoint Y.obj := { residueField := Alg k, hom := Spec.map (CommRingCat.ofHom (evaluation I D z)) }
    let F : Sheaf J M := 0
    let e := (sheafEquivCompSheafFiberIso.{0,1,0} B Y c.S y).app F
    have h := (SmallEtale.sheafEquiv B Y.obj Y.property M).functor.map_isZero (isZero_zero (Sheaf J M))
    have zero := ((Scheme.pointSmallEtale y.hom).sheafFiber.map_isZero h).of_iso e.symm
    change 0 = Module.finrank c.S ((etaleModuleStalkFunctor B Y c.S y).obj F)
    have : Subsingleton ((etaleModuleStalkFunctor B Y c.S y).obj F) := ModuleCat.isZero_iff_subsingleton.mp zero
    exact Module.finrank_zero_of_subsingleton.symm

/-- On every bounded integral component where finite fibres are dense,
the positive-degree connected models and their common equation depend
only on the two input budgets. Only the abstract seed predicate is left
in the implication for each degree and additive character. -/
theorem genericallyFinite_positiveModels (base : EtaleData) (ι : Coeff →+* ℂ) (b c : ℕ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (phase : Phase k p n),
      phase.bounded b → ringChar k ≠ 2 → ∀ (I : Ideal (Poly (Alg k) p)) [I.IsPrime],
      complexity (zeroLocus (Alg k) I) c →
      (∀ H : Poly (Alg k) p, H ∉ I → ∃ z ∈ zeroLocus (Alg k) I, eval z H ≠ 0 ∧ (phase.domain z).Finite) →
      ∀ d : ℕ, affineDim (zeroLocus (Alg k) I) = d → ∃ D : Poly (Alg k) p, D ∉ I ∧ D.totalDegree ≤ N ∧
        complexity (points I D) N ∧ dimAtMost (zeroLocus (Alg k) I \ points I D) ((d:ℤ)-1) ∧
        ∀ (ψ : AddChar k ℂ) (i : ℕ), (base.withGeometricRanks ι).lisse phase ψ (i+1) (points I D) →
          Nonempty (LisseStalkModel (base.withGeometricRanks ι) phase ψ (i+1) (points I D)) := by
  obtain ⟨B,sel⟩ := geometricRanks_finiteGenericPiece base ι b
  let h := b+(B+1)+1
  refine ⟨c+h+c*h,fun k _ _ p n phase size odd I prime C dense d dim ↦ ?_⟩
  have eqI := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K:=Alg k) I
  obtain ⟨_,U,D,_,_,nz,deg,cut,_,uniform⟩ := sel k p n phase odd size (zeroLocus (Alg k) I)
    (by rw [eqI];infer_instance) (by simpa only [eqI] using dense) d dim
  rw [eqI] at nz
  have finite (z : points I D) : (phase.domain z.val).Finite := by
    apply (uniform z.val _).1
    by_contra off
    exact z.property.2 (cut ⟨z.property.1,off⟩)
  have cap : p+(B+1)+1 ≤ h := by dsimp [h]; have := size.1.1; omega
  refine ⟨D,nz,deg.trans (by dsimp [h];omega),(points_complexity I D C deg).enlarge
    (Nat.add_le_add (Nat.add_le_add_left cap c) (Nat.mul_le_mul_left c cap)),points_dimension I D dim nz,?_⟩
  exact fun ψ i ↦ positiveStalkModel I D nz phase size odd finite i base ι ψ

/-- The common generic open for a signed line on a moving graph supplies
the model in every degree together with its complexity and boundary. -/
theorem graph_genericModels (nz : D ∉ I)
    (phase : Phase k p n) (size : phase.bounded b) (odd : ringChar k ≠ 2)
    (v : points I D → Vec (Alg k) n) (domain : ∀ z : points I D, phase.domain z.val = {v z})
    (r u : S₀) (unit : IsUnit u)
    (values : ∀ z : points I D, evaluation I D z r = phase.value z.val (v z) ∧
      evaluation I D z u = phase.unit z.val (v z))
    (base : EtaleData) (ι : Coeff →+* ℂ) {c e t : ℕ} (cc : complexity (zeroLocus (Alg k) I) c)
    (degree : D.totalDegree ≤ t) (dim : affineDim (zeroLocus (Alg k) I) = e) :
    complexity (points I D) (c+(p+(t+1)+1)+c*(p+(t+1)+1)) ∧
      dimAtMost (zeroLocus (Alg k) I \ points I D) ((e:ℤ)-1) ∧
      ∀ (ψ : AddChar k ℂ) (i : ℕ), (base.withGeometricRanks ι).lisse phase ψ i (points I D) →
        Nonempty (LisseStalkModel (base.withGeometricRanks ι) phase ψ i (points I D)) := by
  refine ⟨points_complexity I D cc degree,points_dimension I D dim nz,fun ψ i ↦ ?_⟩
  cases i with
  | zero => exact graph_signedStalkModel I D nz phase size odd v domain r u unit values base ι ψ
  | succ i =>
    apply positiveStalkModel I D nz phase size odd _ i base ι ψ
    intro z
    rw [domain]
    exact Set.finite_singleton _

end DimensionGrowth.Fourier.FiniteParameterChart
