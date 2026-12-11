/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierTameGaloisKernel
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.MatrixTwoTransitive
public import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLineProjModel
public import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLineRigidityOverRing
/-! The deck group of a tame two-puncture kernel cover. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
namespace DimensionGrowth.Fourier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

private theorem scaling_mul {K : Type} [Field K] (u v : Kˣ) :
    projectiveLineScaling u ≫ projectiveLineScaling v = projectiveLineScaling (u*v) := by
  rw [projectiveLineScaling,projectiveLineScaling,
    projectiveLineHom_comp _ _ _ _ _ _ _ _ _ _ (toLaurent_mul_overlapInverseCoordinate_scaling (u*v)),
    RingHom.comp_id]
  · rfl
  all_goals
    refine Polynomial.ringHom_ext (fun r ↦ by simp) ?_
    simp only [coe_eval₂RingHom, eval₂_X, eval₂_C, RingHom.comp_apply,
      RingHom.id_apply,Units.val_mul,mul_inv_rev,map_mul]
    ring

variable {K : Type} [Field K] [IsAlgClosed K]

/-- On a genus-zero curve over the geometric field, two automorphisms over the field
which fix the same two distinct closed points commute. -/
theorem genusZero_twoFixed_commute {X : Scheme.{0}} (q : X ⟶ Spec (.of K))
    [IsCurve K q] [Smooth q] [IsProper q] (zeroGenus : genus q = 0)
    (a b : X) (ha : IsClosed ({a} : Set X)) (hb : IsClosed ({b} : Set X)) (ab : a ≠ b)
    (σ τ : X ≅ X) (σq : σ.hom ≫ q = q) (τq : τ.hom ≫ q = q)
    (σa : σ.hom a = a) (σb : σ.hom b = b) (τa : τ.hom a = a) (τb : τ.hom b = b) :
    σ.hom ≫ τ.hom = τ.hom ≫ σ.hom := by
  classical
  let P := projectiveLine K
  let r := projectiveLine K ↘ Spec (.of K)
  let o := projectiveLineZeroSection K
  let i := projectiveLineInfinitySection K
  let s := IsLocalRing.closedPoint K
  have oq : o ≫ r = 𝟙 _ := by
    rw [show o = affineLineOriginHom K ≫ projectiveLineXChart K from rfl,Category.assoc,
      projectiveLineXChart_comp_structureMorphism, projectiveLineAffineStructureMorphism,
      affineLineOriginHom, ← Spec.map_comp]
    convert Spec.map_id (CommRingCat.of K)
    ext z
    simp
  have iq : i ≫ r = 𝟙 _ := projectiveLineInfinitySection_comp_structureMorphism K
  have ne : o s ≠ i s := by
    have m : o s ∈ Set.range (projectiveLineXChart K).base := ⟨_,rfl⟩
    rw [range_projectiveLineXChart_eq_compl] at m
    intro eq
    exact m ⟨s,eq.symm⟩
  obtain ⟨m,hm,mq⟩ := exists_isIso_projectiveSpaceOver_one_of_genus_eq_zero q zeroGenus
  let h := asIso m
  let e := projectiveLineIsoProjectiveSpaceOver K
  let F := projectiveSpaceOver 1 (Spec (.of K)) ↘ Spec (.of K)
  have closedE (p : P) (hp : IsClosed ({p} : Set P)) :
      IsClosed ({e.hom p} : Set _) := by
    simpa using e.hom.isClosedMap _ hp
  have closedM (p : X) (hp : IsClosed ({p} : Set X)) :
      IsClosed ({m p} : Set _) := by simpa using m.isClosedMap _ hp
  obtain ⟨M,M₀,MInf⟩ := exists_matrixToAut_apply_eq_apply_eq K 1 _ _ _ _
    (closedE (o s) (isClosed_singleton_apply_closedPoint K r o oq))
    (closedE (i s) (isClosed_singleton_apply_closedPoint K r i iq))
    (closedM a ha) (closedM b hb) ((Scheme.homeoOfIso e).injective.ne ne)
    ((Scheme.homeoOfIso h).injective.ne ab)
  let α := (projectiveSpaceMatrixToAut K 1 M).asIso
  let t := e ≪≫ α ≪≫ h.symm
  have hq : h.inv ≫ q = F := h.inv_comp_eq.mpr mq.symm
  have tq : t.hom ≫ q = r := by
    change (e.hom ≫ α.hom ≫ h.inv) ≫ q = _
    simp only [Category.assoc,hq]
    rw [show α.hom ≫ F = F from projectiveSpaceMatrixToAut_hom_comp_structureMorphism K 1 M]
    exact projectiveLineIsoProjectiveSpaceOver_hom_fst K
  have t₀ : t.hom (o s) = a :=
    (congrArg (fun z ↦ h.inv z) M₀).trans ((Scheme.homeoOfIso h).left_inv a)
  have tInf : t.hom (i s) = b :=
    (congrArg (fun z ↦ h.inv z) MInf).trans ((Scheme.homeoOfIso h).left_inv b)
  have scale (γ : X ≅ X) (γq : γ.hom ≫ q = q)
      (γa : γ.hom a = a) (γb : γ.hom b = b) :
      ∃ u : Kˣ, t.hom ≫ γ.hom ≫ t.inv = projectiveLineScaling u := by
    let d := t ≪≫ γ ≪≫ t.symm
    have dr : d.hom ≫ r = r := by
      change (t.hom ≫ γ.hom ≫ t.inv) ≫ r = r
      simp only [Category.assoc,t.inv_comp_eq.mpr tq.symm,γq,tq]
    apply exists_eq_projectiveLineScaling d dr
    · apply ext_of_apply_closedPoint_eq r (by rw [Category.assoc,dr,oq]) oq
      change t.inv (γ.hom (t.hom (o s))) = o s
      rw [t₀,γa,← t₀]
      exact (Scheme.homeoOfIso t).left_inv _
    · apply ext_of_apply_closedPoint_eq r (by rw [Category.assoc,dr,iq]) iq
      change t.inv (γ.hom (t.hom (i s))) = i s
      rw [tInf,γb,← tInf]
      exact (Scheme.homeoOfIso t).left_inv _
  obtain ⟨u,hu⟩ := scale σ σq σa σb
  obtain ⟨v,hv⟩ := scale τ τq τa τb
  have eq : (t.hom ≫ σ.hom ≫ t.inv) ≫ (t.hom ≫ τ.hom ≫ t.inv) =
      (t.hom ≫ τ.hom ≫ t.inv) ≫ (t.hom ≫ σ.hom ≫ t.inv) := by
    rw [hu,hv,scaling_mul,scaling_mul,mul_comm]
  simpa using congrArg (fun f ↦ t.inv ≫ f ≫ t.hom) eq


open EtaleCompactSections.ParameterProjectiveLine EllipticArtinSchreier
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra

variable {U : Scheme.{0}} [irr : IrreducibleSpace U] {j : U ⟶ binaryProjectiveLine K} [IsOpenImmersion j]
local instance : IsIntegral (binaryProjectiveLine K) := lineIntegral K
local instance : IsProper (projToSpecCoeff K 1) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff K 1
local instance : Smooth (projToSpecCoeff K 1) := smooth_projToSpecCoeff K 1
local instance : IsCurve K (projToSpecCoeff K 1) := { topologicalKrullDim_eq_one := lineDimension K }
local instance : ConnectedSpace U := @IrreducibleSpace.connectedSpace U _ irr

include irr in
/-- Every two deck maps commute when the actual smooth compactification has genus zero
and there are exactly two punctures on each side. -/
theorem CoverCompactification.deck_commute_of_twoPunctures
    (A : FiniteEtaleOver U) [PreGaloisCategory.IsGalois A]
    (C : CoverCompactification K (projToSpecCoeff K 1) j A.hom)
    (down : Option Unit ≃ punctures K j) (genusZero : genus C.q = 0)
    (two : Nat.card {x : C.Vb // x ∉ Set.range C.j} = 2) (g h : Aut A) :
    g.asIso.hom ≫ h.asIso.hom = h.asIso.hom ≫ g.asIso.hom := by
  classical
  have conn : ConnectedSpace A.left := connectedSpace_left_of_isConnected A inferInstance
  have : ConnectedSpace ((𝟭 Scheme).obj A.left) := conn
  have : Nonempty ((𝟭 Scheme).obj A.left) := @ConnectedSpace.toNonempty A.left _ conn
  have : Nonempty U := @IrreducibleSpace.toNonempty U _ irr
  have : IsCurve K (j ≫ projToSpecCoeff K 1) := isCurve_comp_of_isOpenImmersion_of_nonempty K (projToSpecCoeff K 1) j
  have : Smooth (j ≫ projToSpecCoeff K 1) := inferInstance
  let B := {x : C.Vb // x ∉ Set.range C.j}
  have : Finite B := C.finite_compl.to_subtype
  obtain ⟨f,onto,fb⟩ := CoverCompactification.boundary_surjective j A.hom C
  have bij : Function.Bijective f := (Nat.bijective_iff_surjective_and_card f).mpr ⟨onto, by
    rw [two,← Nat.card_congr down,Finite.card_option]; simp⟩
  let e := Equiv.ofBijective f bij
  let a := e.symm (down none)
  let b := e.symm (down (some ()))
  have diff : a.val ≠ b.val := by
    intro eq
    have absurdEq : (none : Option Unit) = some () := down.injective (e.symm.injective (Subtype.ext eq : a = b))
    cases absurdEq
  let γ (g : Aut A) := C.extendIso (j ≫ projToSpecCoeff K 1) rfl
    ((MorphismProperty.Over.forget _ _ _ ⋙ Over.forget _).mapIso g.asIso) (MorphismProperty.Over.w _)
  have overBase (g) : (γ g).hom ≫ C.fb = C.fb :=
    C.extend_comp_fb (j ≫ projToSpecCoeff K 1) rfl g.asIso.hom.left (MorphismProperty.Over.w g.asIso.hom)
  have overK (g) : (γ g).hom ≫ C.q = C.q := by
    rw [← C.hq,← Category.assoc,overBase]
  have extn (g) : C.j ≫ (γ g).hom = g.asIso.hom.left ≫ C.j :=
    C.j_comp_extend (j ≫ projToSpecCoeff K 1) rfl g.asIso.hom.left (MorphismProperty.Over.w g.asIso.hom)
  have : IsIntegral C.Vb := C.isCurve.toIsVariety.toIsIntegral
  have eqRange := preimage_opensRange_eq_of_comp_eq K (projToSpecCoeff K 1) j A.hom C.q C.j C.fb C.w C.hq
  have pre (x : C.Vb) : C.fb x ∈ Set.range j ↔ x ∈ Set.range C.j := SetLike.ext_iff.mp eqRange x
  have fix (g) (z : B) : (γ g).hom z.val = z.val := by
    have same : C.fb ((γ g).hom z.val) = C.fb z.val := congrArg (fun t : C.Vb ⟶ _ ↦ t z.val) (overBase g)
    let v : B := ⟨(γ g).hom z.val,fun h ↦ z.property ((pre _).mp (same ▸ (pre _).mpr h))⟩
    exact congrArg Subtype.val (bij.1 (Subtype.ext ((fb v).trans (same.trans (fb z).symm))))
  have ge := genusZero_twoFixed_commute C.q genusZero a.val b.val (C.isClosed_compl _ a.property)
    (C.isClosed_compl _ b.property) diff (γ g) (γ h) (overK g) (overK h) (fix g a) (fix g b) (fix h a) (fix h b)
  apply MorphismProperty.Over.Hom.ext
  change g.asIso.hom.left ≫ h.asIso.hom.left = h.asIso.hom.left ≫ g.asIso.hom.left
  apply (cancel_mono C.j).mp
  calc
    _ = C.j ≫ (γ g).hom ≫ (γ h).hom := by rw [Category.assoc,← extn,← Category.assoc,← extn,Category.assoc]
    _ = C.j ≫ (γ h).hom ≫ (γ g).hom := congrArg (C.j ≫ ·) ge
    _ = _ := by rw [← Category.assoc,extn,Category.assoc,extn,Category.assoc]

variable {S M : Type} [Field S] [Finite S] [CharP S 2] [AddCommGroup M] [Module S M]
    [FiniteDimensional S M] {ρ : Representation S (GeometricGroup K) M}

private theorem commuting_deck_smul {Z : Scheme.{0}} [ConnectedSpace Z] (η : GeometricPoint Z)
    (A : FiniteEtaleOver Z) [PreGaloisCategory.IsGalois A] (y : (finiteEtaleFiberFunctor η).obj A)
    (comm : ∀ a b : Aut A,a.asIso.hom ≫ b.asIso.hom = b.asIso.hom ≫ a.asIso.hom)
    (g h : EtaleFundamentalGroup Z η) : g • h • y = h • g • y := by
  let F := finiteEtaleFiberFunctor η
  have deck (v : (finiteEtaleFiberFunctor η).obj A) :
      ∃ a : Aut A, F.map a.asIso.hom y = v :=
    (PreGaloisCategory.evaluation_aut_bijective_of_isGalois (finiteEtaleFiberFintypeFunctor Z η) A y).2 v
  obtain ⟨a,ha⟩ := deck (g • y)
  obtain ⟨b,hb⟩ := deck (h • y)
  have nat (γ : EtaleFundamentalGroup Z η) (f : A ⟶ A) :
      γ • F.map f y = F.map f (γ • y) := NatTrans.naturality_apply γ.asIso.hom f y
  calc
    _ = F.map b.asIso.hom (g • y) := (congrArg (g • ·) hb.symm).trans (nat g _)
    _ = F.map (a.asIso.hom ≫ b.asIso.hom) y := congrArg (F.map b.asIso.hom) ha.symm
    _ = F.map (b.asIso.hom ≫ a.asIso.hom) y := congrArg (fun f : A ⟶ A ↦ F.map f y) (comm a b)
    _ = F.map a.asIso.hom (h • y) := congrArg (F.map a.asIso.hom) hb
    _ = h • (g • y) := (nat h _).symm.trans (congrArg (h • ·) ha)

omit [IsAlgClosed K] [Finite S] [CharP S 2] [FiniteDimensional S M] in
include irr in
/-- The action on a Galois fibre is opposite to the deck action. Hence commuting deck
maps of the pointed kernel cover imply commuting residual monodromy. -/
theorem commute_of_kernelCover_deck_commute (A : FiniteEtaleOver U)
    [PreGaloisCategory.IsGalois A] (y : (finiteEtaleFiberFunctor (curveGeometricGenericPoint K j)).obj A)
    (stab : ∀ g : GeometricGroup K, curveGenericMonodromy K j g • y = y ↔ ρ g = 1)
    (comm : ∀ a b : Aut A,a.asIso.hom ≫ b.asIso.hom = b.asIso.hom ≫ a.asIso.hom)
    (g h : GeometricGroup K) : Commute (ρ g) (ρ h) := by
  let π := curveGenericMonodromy K j
  have eq : π (g*h) • y = π (h*g) • y := by
    simpa only [map_mul,mul_smul] using commuting_deck_smul _ A y comm (π g) (π h)
  have ker := (stab ((h*g)⁻¹*(g*h))).mp (by change π ((h*g)⁻¹*(g*h)) • y = y; rw [map_mul,map_inv,mul_smul,eq,inv_smul_smul])
  have one : ρ.asGroupHom ((h*g)⁻¹*(g*h)) = 1 := Units.ext ker
  rw [map_mul,map_inv,inv_mul_eq_one] at one
  exact congrArg Units.val (by simpa only [map_mul] using one.symm : ρ.asGroupHom g * ρ.asGroupHom h = ρ.asGroupHom h * ρ.asGroupHom g)


/-- Prime-to-characteristic residual monodromy on a twice-punctured geometric line has
commutative image, in every residual rank. -/
theorem GenericCurveLocalSystem.commute_of_twoPunctures_primeToChar (A : GenericCurveLocalSystem K j ρ)
    (down : Option Unit ≃ punctures K j) (prime : ¬ringChar K ∣ ρ.ker.index)
    (g h : GeometricGroup K) : Commute (ρ g) (ρ h) := by
  classical
  obtain ⟨B,y,gal,degree,stab⟩ := A.exists_kernelCover
  have conn : ConnectedSpace B.left := connectedSpace_left_of_isConnected B inferInstance
  have : ConnectedSpace ((𝟭 Scheme).obj B.left) := conn
  obtain ⟨C⟩ := nonempty_puncturedLine_coverCompactification j B
  have tame (z : C.Vb) (hz : z ∉ Set.range C.j) :
      ¬ringChar ((binaryProjectiveLine K).residueField (C.fb z)) ∣ CurveRamification.index C.fb z := by
    have dvd := CoverCompactification.index_dvd_degree_of_galois j B C _ y z hz
    change CurveRamification.index C.fb z ∣ CoverCompactification.coverDegree j B.hom C at dvd
    rw [CoverCompactification.coverDegree_eq_fiberCard j B C (curveGeometricGenericPoint K j),degree] at dvd
    let v := C.fb z
    let : Algebra K ((binaryProjectiveLine K).residueField v) := ((Scheme.ΓSpecIso (.of K)).inv ≫
      (projToSpecCoeff K 1).appTop ≫ (binaryProjectiveLine K).Γevaluation v).hom.toAlgebra
    have hc := Algebra.ringChar_eq K ((binaryProjectiveLine K).residueField v)
    exact fun h ↦ prime (hc ▸ dvd_trans h dvd)
  obtain ⟨genusZero,two⟩ := CoverCompactification.genusZero_twoPunctures_of_differentDegree j B.hom C down
    (CoverCompactification.differentDegree_add_boundary_of_tame j B.hom C down tame).le
  exact commute_of_kernelCover_deck_commute B y stab
    (CoverCompactification.deck_commute_of_twoPunctures B C down genusZero two) g h

open Module
attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite

/-- The degree-one rank formula from Grothendieck–Ogg–Shafarevich for every nontrivial simple
prime-to-characteristic residual constituent on a twice-punctured geometric line. -/
theorem CommonConductorCover.lowerRank_of_twoPunctures_primeToChar
    {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
    {L : E.curveSystem k P} {Q : CurveReduction E L} (D : DescendedCurveCohomology Q)
    (T : CommonConductorCover Q)
    {V : Type} [AddCommGroup V] [Module (IsLocalRing.ResidueField Q.R) V]
    [FiniteDimensional (IsLocalRing.ResidueField Q.R) V]
    {σ : Representation (IsLocalRing.ResidueField Q.R) (GeometricGroup (Alg k)) V}
    (A : GenericCurveLocalSystem (Alg k) D.u σ)
    (h : GenericSubquotient (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ) σ)
    (simple : σ.IsIrreducible) (nt : ∃ g, σ g ≠ 1) (oddChar : ringChar k ≠ 2)
    (down : Option Unit ≃ punctures (Alg k) D.u) (prime : ¬ringChar k ∣ σ.ker.index) :
    T.lowerRank D A h := by
  have hprime : ¬ringChar (Alg k) ∣ σ.ker.index := by rwa [← Algebra.ringChar_eq k (Alg k)]
  exact T.lowerRank_of_commutativePrimeToChar D A h simple nt oddChar down prime
    (A.commute_of_twoPunctures_primeToChar down hprime)

end DimensionGrowth.Fourier
