/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierTameKernelDifferent
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveTwoPunctureAssembly
public import StacksFrontier.AlgebraicGeometry.Curves.EtaleCoverGenus
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GaloisCategoryTransitivity
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GeometricFibreDegree
public import StacksFrontier.RingTheory.DiscreteValuationRing.EppRamificationTransport
/-! Ramification indices and degrees in a Galois compactification. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.DiscreteValuationRing.Ramification
namespace DimensionGrowth.Fourier
open CurveRamification
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

private theorem index_comp_iso {X Y Z : Scheme.{0}} (σ : Z ≅ X) (f : X ⟶ Y) (z : Z) :
    index (σ.hom ≫ f) z = index f (σ.hom z) := by
  have : IsIso (σ.hom.stalkMap z) := ((isIso_iff_isIso_stalkMap σ.hom).mp σ.isIso_hom).2 z
  let e := (asIso (σ.hom.stalkMap z)).commRingCatIsoToRingEquiv
  let : Algebra (Y.presheaf.stalk (f (σ.hom z))) (X.presheaf.stalk (σ.hom z)) := (f.stalkMap (σ.hom z)).hom.toAlgebra
  let : Algebra (Y.presheaf.stalk (f (σ.hom z))) (Z.presheaf.stalk z) := ((σ.hom ≫ f).stalkMap z).hom.toAlgebra
  exact (Stacks.DiscreteValuationRing.EppLevelInduction.ramificationIdx'_maximalIdeal_eq_of_ringEquiv_square
    (RingEquiv.refl (Y.presheaf.stalk (f (σ.hom z)))) e (fun r ↦ by
      change (σ.hom ≫ f).stalkMap z r = σ.hom.stalkMap z (f.stalkMap (σ.hom z) r)
      rw [Scheme.Hom.stalkMap_comp]
      rfl)).symm

/-- If all deck transformations of a Galois étale open cover extend to the compactification,
the extensions act transitively on every fibre of any finite flat compactification. -/
theorem exists_extended_aut_on_fiber {U X Y : Scheme.{0}} [ConnectedSpace U]
    (j : U ⟶ Y) [IsOpenImmersion j] (A : FiniteEtaleOver U) [PreGaloisCategory.IsGalois A]
    [Finite (Aut A)] (i : A.left ⟶ X) [IsOpenImmersion i] [IsDominant i]
    (f : X ⟶ Y) [IsFinite f] [UniversallyOpen f] (sq : IsPullback i A.hom f j)
    (pre : ∀ x : X, f x ∈ Set.range j ↔ x ∈ Set.range i)
    (σ : Aut A → (X ≅ X)) (comm : ∀ g,(σ g).hom ≫ f = f)
    (extn : ∀ g, i ≫ (σ g).hom = g.asIso.hom.left ≫ i)
    {x y : X} (hxy : f x = f y) : ∃ g : Aut A, (σ g).hom x = y := by
  classical
  let P := pullback f f
  let l : P ⟶ X := pullback.fst f f
  let r : P ⟶ X := pullback.snd f f
  have lr : l ≫ f = r ≫ f := pullback.condition
  let graph (g : Aut A) : X ⟶ P := pullback.lift (𝟙 X) (σ g).hom (by rw [Category.id_comp,comm])
  have gl (g : Aut A) : graph g ≫ l = 𝟙 _ := pullback.lift_fst _ _ _
  have gr (g : Aut A) : graph g ≫ r = (σ g).hom := pullback.lift_snd _ _ _
  have gfinite (g : Aut A) : IsFinite (graph g) :=
    MorphismProperty.of_postcomp (W := @IsFinite) (W' := @IsSeparated) _ l inferInstance
      (by rw [gl]; infer_instance)
  let H : Set P := ⋃ g,Set.range (graph g)
  have hcl : IsClosed H := isClosed_iUnion_of_finite fun g ↦ (graph g).isClosedMap.isClosed_range
  let T := l ⁻¹ᵁ i.opensRange
  let a : T.toScheme ⟶ A.left := IsOpenImmersion.lift i (T.ι ≫ l) (by
    rintro _ ⟨t,rfl⟩; exact t.property)
  have aeq : a ≫ i = T.ι ≫ l := IsOpenImmersion.lift_fac _ _ _
  let b : T.toScheme ⟶ A.left := IsOpenImmersion.lift i (T.ι ≫ r) (by
    rintro _ ⟨t,rfl⟩
    refine (pre _).mp ?_
    have h : f (l t.val) = f (r t.val) := congrArg (fun m : P ⟶ Y ↦ m t.val) lr
    exact h ▸ (pre _).mpr t.property)
  have beq : b ≫ i = T.ι ≫ r := IsOpenImmersion.lift_fac _ _ _
  have ab : a ≫ A.hom = b ≫ A.hom := by
    rw [← cancel_mono j,Category.assoc,Category.assoc,← sq.w,← Category.assoc,← Category.assoc,aeq,beq,Category.assoc,Category.assoc,lr]
  let Q := pullback A.hom A.hom
  let tmap : T.toScheme ⟶ Q := pullback.lift a b ab
  let qmap : Q ⟶ P := pullback.lift (pullback.fst _ _ ≫ i) (pullback.snd _ _ ≫ i) (by
    rw [Category.assoc,Category.assoc,sq.w,pullback.condition_assoc])
  have tq : tmap ≫ qmap = T.ι := by
    apply pullback.hom_ext
    · simpa [tmap,qmap,Category.assoc] using aeq
    · simpa [tmap,qmap,Category.assoc] using beq
  have gq (g : Aut A) : finiteEtaleAutGraph A g ≫ qmap = i ≫ graph g := by
    apply pullback.hom_ext
    · simp [qmap,graph,Category.assoc,finiteEtaleAutGraph_fst_assoc]
    · simpa [qmap,graph,Category.assoc,finiteEtaleAutGraph_snd_assoc] using (extn g).symm
  have trange : (T : Set P) ⊆ H := by
    intro z hz
    let t : T.toScheme := ⟨z,hz⟩
    obtain ⟨g,v,hv⟩ := exists_finiteEtaleAutGraph_apply A (tmap t)
    refine Set.mem_iUnion.mpr ⟨g,i v,?_⟩
    have hl : (graph g) (i v) = qmap (finiteEtaleAutGraph A g v) :=
      congrArg (fun m : A.left ⟶ P ↦ m v) (gq g).symm
    exact (hl.trans (congrArg (fun q ↦ qmap q) hv)).trans (congrArg (fun m : T.toScheme ⟶ P ↦ m t) tq)
  have hdense : Dense (T : Set P) := i.denseRange.preimage l.isOpenMap
  have un : H = Set.univ := (hdense.mono trange).closure_eq ▸ hcl.closure_eq.symm
  obtain ⟨z,hl,hr⟩ := Scheme.Pullback.exists_preimage_pullback x y hxy
  obtain ⟨g,v,hv⟩ := Set.mem_iUnion.mp (show z ∈ H from un.symm ▸ Set.mem_univ _)
  have h₁ : l (graph g v) = v := congrArg (fun m : X ⟶ X ↦ m v) (gl g)
  have h₂ : r (graph g v) = (σ g).hom v := congrArg (fun m : X ⟶ X ↦ m v) (gr g)
  exact ⟨g,((congrArg (fun z ↦ (σ g).hom z) (hl.symm.trans ((congrArg (fun z ↦ l z) hv).symm.trans h₁))).trans
    (h₂.symm.trans ((congrArg (fun z ↦ r z) hv).trans hr)))⟩


open EtaleCompactSections.ParameterProjectiveLine EllipticArtinSchreier
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] [IsAlgClosed K] {U : Scheme.{0}} [irr : IrreducibleSpace U]
    (j : U ⟶ binaryProjectiveLine K) [IsOpenImmersion j]

local instance : IsIntegral (binaryProjectiveLine K) := lineIntegral K
local instance : IsProper (projToSpecCoeff K 1) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff K 1
local instance : Smooth (projToSpecCoeff K 1) := smooth_projToSpecCoeff K 1
local instance : IsCurve K (projToSpecCoeff K 1) := { topologicalKrullDim_eq_one := lineDimension K }
local instance : ConnectedSpace U := @IrreducibleSpace.connectedSpace U _ irr

variable (A : FiniteEtaleOver U) [PreGaloisCategory.IsGalois A]
    (C : CoverCompactification K (projToSpecCoeff K 1) j A.hom)

local instance kernelCoverConnected : ConnectedSpace ((𝟭 Scheme).obj A.left) :=
  connectedSpace_left_of_isConnected A inferInstance

omit [IsAlgClosed K] in
private theorem modelRank :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank C.fb (CoverCompactification.coverDegree j A.hom C) := by
  have : IsNormal (binaryProjectiveLine K) :=
    isNormal_of_isRegular _ (isRegular_of_smooth_over_field (projToSpecCoeff K 1))
  have : IsIntegral C.Vb := C.isCurve.toIsVariety.toIsIntegral
  have : IsDominant C.fb := CoverCompactification.dominant_of_etale_cover j A.hom C
  exact isFiniteLocallyFreeOfRank_degreeOver_of_not_constant C.q (projToSpecCoeff K 1) C.fb C.hq
    (not_constant_of_isDominant C.q (projToSpecCoeff K 1) C.fb C.hq)

include irr in
/-- In a smooth compactification of a connected Galois étale cover, every index above a missing
point divides the degree of the function-field extension. -/
theorem CoverCompactification.index_dvd_degree_of_galois
    (s : GeometricPoint U) (y₀ : (finiteEtaleFiberFunctor s).obj A)
    (x : C.Vb) (hx : x ∉ Set.range C.j) :
    index C.fb x ∣ (letI : ConnectedSpace ((𝟭 Scheme).obj A.left) :=
      connectedSpace_left_of_isConnected A inferInstance; CoverCompactification.coverDegree j A.hom C) := by
  classical
  have hconn : ConnectedSpace A.left := connectedSpace_left_of_isConnected A inferInstance
  have : ConnectedSpace ((𝟭 Scheme).obj A.left) := hconn
  have : Nonempty U := @IrreducibleSpace.toNonempty U _ irr
  have : Nonempty ((𝟭 Scheme).obj A.left) := @ConnectedSpace.toNonempty A.left _ hconn
  have : IsIntegral C.Vb := C.isCurve.toIsVariety.toIsIntegral
  have : IsDominant C.fb := CoverCompactification.dominant_of_etale_cover j A.hom C
  have : IsDominant C.j := Stacks.Chow.isDominant_of_isOpenImmersion C.j
  have : IsCurve K (j ≫ projToSpecCoeff K 1) := isCurve_comp_of_isOpenImmersion_of_nonempty K (projToSpecCoeff K 1) j
  have : Smooth (j ≫ projToSpecCoeff K 1) := inferInstance
  have hrank := modelRank j A C
  obtain ⟨_,hf,hfp⟩ := (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation C.fb).mp
    (Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree C.fb (CoverCompactification.coverDegree j A.hom C))
  have : Finite (Aut A) := Finite.of_equiv ((finiteEtaleFiberFintypeFunctor U s).obj A) <|
    (PreGaloisCategory.evaluationEquivOfIsGalois (finiteEtaleFiberFintypeFunctor U s) A y₀).symm
  let σ (g : Aut A) := C.extendIso (j ≫ projToSpecCoeff K 1) rfl
    ((MorphismProperty.Over.forget _ _ _ ⋙ Over.forget _).mapIso g.asIso) (MorphismProperty.Over.w _)
  have comm (g) : (σ g).hom ≫ C.fb = C.fb := C.extend_comp_fb (j ≫ projToSpecCoeff K 1) rfl g.asIso.hom.left (MorphismProperty.Over.w g.asIso.hom)
  have extn (g) : C.j ≫ (σ g).hom = g.asIso.hom.left ≫ C.j := C.j_comp_extend (j ≫ projToSpecCoeff K 1) rfl g.asIso.hom.left (MorphismProperty.Over.w g.asIso.hom)
  have rangeEq := preimage_opensRange_eq_of_comp_eq K (projToSpecCoeff K 1) j A.hom C.q C.j C.fb C.w C.hq
  have pre (z : C.Vb) : C.fb z ∈ Set.range j ↔ z ∈ Set.range C.j := SetLike.ext_iff.mp rangeEq z
  have same (z : C.Vb) (hz : C.fb z = C.fb x) : index C.fb z = index C.fb x := by
    obtain ⟨g,hg⟩ := exists_extended_aut_on_fiber j A C.j C.fb C.isPullback pre σ comm extn hz
    have hi := index_comp_iso (σ g) C.fb z
    rw [comm,hg] at hi
    exact hi
  let D := C.finite_compl.toFinset
  have mem (z : C.Vb) : z ∈ D ↔ z ∉ Set.range C.j := C.finite_compl.mem_toFinset
  have contain (z : C.Vb) (hz : C.fb z = C.fb x) : z ∈ D := (mem z).mpr (fun h ↦
    hx ((pre x).mp (hz ▸ (pre z).mpr h)))
  have sum := sum_index_fiber C.q (projToSpecCoeff K 1) C.fb C.hq (C.fb x) D
    (fun z m ↦ C.isClosed_compl z ((mem z).mp m)) contain
  let E := D.filter (fun z ↦ C.fb z = C.fb x)
  have sameSum : (∑ z ∈ D, if C.fb z = C.fb x then (index C.fb z : ℤ) else 0) =
      E.card * (index C.fb x : ℤ) := by
    rw [← Finset.sum_filter]
    change (∑ z ∈ E,(index C.fb z : ℤ)) = _
    calc
      _ = ∑ _z ∈ E,(index C.fb x : ℤ) := Finset.sum_congr rfl (fun z h ↦ congrArg _ (same z (Finset.mem_filter.mp h).2))
      _ = _ := by simp
  refine ⟨E.card,?_⟩
  change degreeOver C.fb = index C.fb x * E.card
  rw [mul_comm]
  exact_mod_cast sum.symm.trans sameSum


omit [IsAlgClosed K] in
/-- On the smooth compactification of an étale kernel cover, the degree used by
Riemann–Hurwitz equals its number of sheets at the geometric generic point. -/
theorem CoverCompactification.coverDegree_eq_fiberCard (s : GeometricPoint U) :
    CoverCompactification.coverDegree j A.hom C = Nat.card ((finiteEtaleFiberFunctor s).obj A) := by
  have hr := modelRank j A C
  have h₁ : Stacks.Morphisms.IsFiniteLocallyFreeOfRank A.hom (CoverCompactification.coverDegree j A.hom C) :=
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank.of_isPullback C.isPullback
  have h₂ := isFiniteLocallyFreeOfRank_natCard_finiteEtaleFiber s A
  let u := @Classical.arbitrary U (@IrreducibleSpace.toNonempty U _ irr)
  exact (((Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq A.hom _).mp h₁) u).symm.trans
    (((Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq A.hom _).mp h₂) u)

include irr in
/-- For prime-to-characteristic geometric monodromy, every kernel cover in the actual
residual local system's two-puncture test has rational compactification with two punctures. -/
theorem GenericCurveLocalSystem.rationalTwoPunctureKernel_of_primeToChar
    {S M : Type} [Field S] [Finite S] [CharP S 2] [AddCommGroup M] [Module S M]
    {ρ : Representation S (GeometricGroup K) M} (L : GenericCurveLocalSystem K j ρ)
    (down : Option Unit ≃ punctures K j) (prime : ¬ ringChar K ∣ ρ.ker.index) :
    L.RationalTwoPunctureKernel := by
  apply L.rationalTwoPunctureKernel_of_tame j down
  intro B y gal stab C x hx
  let η := curveGeometricGenericPoint K j
  let π := curveGenericMonodromy K j
  let H := MulAction.stabilizer (EtaleFundamentalGroup U η) y
  have hker : ρ.ker = H.comap π.toMonoidHom := by
    ext g
    exact (stab g).symm
  have horb : MulAction.orbit (EtaleFundamentalGroup U η) y = Set.univ := by
    refine Set.eq_univ_of_forall fun z ↦ MulAction.mem_orbit_iff.mpr ?_
    exact Stacks.FundamentalGroup.exists_aut_app_eq_of_isConnected (finiteEtaleFiberFunctor η) B y z
  have hi : Nat.card ((finiteEtaleFiberFunctor η).obj B) = ρ.ker.index := by
    rw [hker,Subgroup.index_comap_of_surjective _ (curveGenericMonodromy_surjective K j)]
    change _ = Nat.card ((EtaleFundamentalGroup U η) ⧸ H)
    rw [← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (EtaleFundamentalGroup U η) y),horb,Nat.card_univ]
  have dvd := CoverCompactification.index_dvd_degree_of_galois j B C η y x hx
  change index C.fb x ∣ CoverCompactification.coverDegree j B.hom C at dvd
  rw [CoverCompactification.coverDegree_eq_fiberCard j B C η,hi] at dvd
  let v := C.fb x
  let : Algebra K ((binaryProjectiveLine K).residueField v) := ((Scheme.ΓSpecIso (.of K)).inv ≫
    (projToSpecCoeff K 1).appTop ≫ (binaryProjectiveLine K).Γevaluation v).hom.toAlgebra
  have hc := Algebra.ringChar_eq K ((binaryProjectiveLine K).residueField v)
  exact fun h ↦ prime (hc ▸ dvd_trans h dvd)


section Conductor
open Module
attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
    {L : E.curveSystem k P} {Q : CurveReduction E L} (D : DescendedCurveCohomology Q)
    (T : CommonConductorCover Q)
variable {M : Type} [AddCommGroup M] [Module (IsLocalRing.ResidueField Q.R) M]
    [FiniteDimensional (IsLocalRing.ResidueField Q.R) M]
    {σ : Representation (IsLocalRing.ResidueField Q.R) (GeometricGroup (Alg k)) M}

/-- The original common-cover first-rank conductor equation for a two-puncture simple system
of odd monodromy order prime to the characteristic. -/
theorem CommonConductorCover.lowerRank_of_oddPrimeToChar
    (A : GenericCurveLocalSystem (Alg k) D.u σ)
    (h : GenericSubquotient (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ) σ)
    (simple : σ.IsIrreducible) (nt : ∃ g, σ g ≠ 1) (oddChar : ringChar k ≠ 2)
    (down : Option Unit ≃ punctures (Alg k) D.u)
    (prime : ¬ringChar k ∣ σ.ker.index)
    (odd : Odd σ.ker.index) : T.lowerRank D A h := by
  have ker : σ.ker = σ.asGroupHom.ker := by
    ext g
    exact ⟨fun e ↦ Units.ext e,fun e ↦ congrArg Units.val e⟩
  have cp : (ringChar k).Coprime (Nat.card σ.asGroupHom.range) :=
    (CharP.char_is_prime k (ringChar k)).coprime_iff_not_dvd.mpr (by rwa [ker,Subgroup.index_ker] at prime)
  have hprime : ¬ ringChar (Alg k) ∣ σ.ker.index := by rwa [← Algebra.ringChar_eq k (Alg k)]
  exact T.lowerRank_of_oddRationalKernel D A h simple nt oddChar (T.wildKernel_of_coprime h cp)
    down (A.rationalTwoPunctureKernel_of_primeToChar D.u down hprime) odd

/-- For a nontrivial simple system with commutative geometric image, including rank one,
prime-to-characteristic monodromy suffices for the original first-rank equation. -/
theorem CommonConductorCover.lowerRank_of_commutativePrimeToChar
    (A : GenericCurveLocalSystem (Alg k) D.u σ)
    (h : GenericSubquotient (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ) σ)
    (simple : σ.IsIrreducible) (nt : ∃ g, σ g ≠ 1) (oddChar : ringChar k ≠ 2)
    (down : Option Unit ≃ punctures (Alg k) D.u)
    (prime : ¬ringChar k ∣ σ.ker.index)
    (comm : ∀ g h, Commute (σ g) (σ h)) : T.lowerRank D A h :=
  T.lowerRank_of_oddPrimeToChar D A h simple nt oddChar down prime
    (odd_kernelIndex_of_commutative_irreducible σ simple comm)

end Conductor
end DimensionGrowth.Fourier
