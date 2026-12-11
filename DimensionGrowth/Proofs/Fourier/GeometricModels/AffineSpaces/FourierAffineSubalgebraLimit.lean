/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictQcqsRefinement
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierArithmeticSurfaceStalk
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Descent.LimitPresentation
public import StacksFrontier.RingTheory.NoetherNormalization.Basic

/-! Fixed-exponent cohomology over directed unions of subalgebras of bounded
transcendence degree, for coefficients pulled back from a finite stage. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
namespace DimensionGrowth
open EtaleCompactSections Stacks.EtaleCohomology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable (K B : Type) [Field K] [CommRing B] [Nontrivial B] [Algebra K B]
local notation "stage" s:arg => Algebra.adjoin K ((s : Finset B) : Set B)

/-- Each finitely generated subalgebra of an algebra of transcendence degree
at most d has Krull dimension at most d. -/
theorem fourierAffineSubalgebra_dimension (d : ℕ) (tr : Algebra.trdeg K B ≤ d) (s : Finset B) :
    topologicalKrullDim (Spec (.of (stage s))) ≤ d := by
  have : Algebra.FiniteType K (stage s) := .adjoin_of_finite s.finite_toSet
  obtain ⟨n,φ,dim,inj,_⟩ := noether_normalization_global (k := K) (T := stage s)
  have le := lift_trdeg_le_of_injective φ inj
  simp only [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_id] at le
  have nd : n ≤ d := Nat.cast_le.mp (le.trans ((trdeg_le_of_injective (stage s).val Subtype.val_injective).trans tr))
  change topologicalKrullDim (PrimeSpectrum (stage s)) ≤ d
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,← dim]
  exact_mod_cast nd

/-- For a sheaf pulled back from one finite stage of an affine algebra,
a fixed-exponent vanishing bound on all finitely generated subalgebras gives
the same bound at the limit. -/
theorem fourierAffineSubalgebra_limit (s : Finset B) (m d : ℕ)
    (levels : ∀ t : Finset B, FourierAnnihilatorBound (Spec (.of (stage t))) m d)
    (F : Sheaf (Spec (.of (stage s))).smallEtaleTopology AddCommGrpCat.{1})
    (ann : m • 𝟙 F = 0) (q : ℕ) (high : d < q) :
    Subsingleton (Sheaf.H.{1} ((etaleAbelianInverseImage.{0,0}
      (Spec.map (CommRingCat.ofHom (stage s).val.toRingHom))).obj F) q) := by
  classical
  let D := (finsetSubalgebraDiagram K B).op ⋙ Scheme.Spec
  let c := Scheme.Spec.mapCone (finsetSubalgebraCocone K B).op
  have hc : IsLimit c := isLimitOfPreserves Scheme.Spec (finsetSubalgebraIsColimit (A := K) (B := B)).op
  have aff {i j : (Finset B)ᵒᵖ} (v : i ⟶ j) : IsAffineHom (D.map v) := inferInstanceAs (IsAffineHom (Spec.map _))
  have compact (i : (Finset B)ᵒᵖ) : CompactSpace (D.obj i) := inferInstanceAs (CompactSpace (Spec _))
  have qs (i : (Finset B)ᵒᵖ) : QuasiSeparatedSpace (D.obj i) := inferInstanceAs (QuasiSeparatedSpace (Spec _))
  apply (EtaleBaseChange.qcqs_limit_cohomology_zero_iff D c hc (op s) F q).mpr
  intro j v G e y
  let P := etaleAbelianInverseImage.{0,0} (D.map v)
  have := etaleAbelianInverseImage_additive.{0,0} (D.map v)
  have z := levels j.unop (P.obj F) (coefficientAnnihilator_map P ann) q high
  have : Subsingleton (Sheaf.H.{1} G q) := ((Sheaf.functorH.{1} _ q).mapIso e).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.2 z
  exact ⟨j,𝟙 j,by rw [Subsingleton.elim y 0,map_zero]⟩

/-- A geometric algebra of transcendence degree at most d satisfies the
given geometric affine bound for every binary-power sheaf pulled back from a finite stage. -/
theorem fourierAffineSubalgebra_geometricLimit {d : ℕ} (geom : FourierGeometricAffineBound d) [IsSepClosed K] [NeZero (2 : K)]
    (tr : Algebra.trdeg K B ≤ d) (s : Finset B)
    (F : Sheaf (Spec (.of (stage s))).smallEtaleTopology AddCommGrpCat.{1})
    (a q : ℕ) (ann : 2^a • 𝟙 F = 0) (high : d < q) :
    Subsingleton (Sheaf.H.{1} ((etaleAbelianInverseImage.{0,0}
      (Spec.map (CommRingCat.ofHom (stage s).val.toRingHom))).obj F) q) := by
  apply fourierAffineSubalgebra_limit K B s (2^a) d _ F ann q high
  intro t
  let f := Spec.algebraMap K (stage t)
  have : Algebra.FiniteType K (stage t) := .adjoin_of_finite t.finite_toSet
  have : LocallyOfFiniteType f := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  exact geom K f (fourierAffineSubalgebra_dimension K B d tr t) a

/-- A geometric algebra of transcendence degree at most two satisfies the
affine surface bound for every binary-power sheaf pulled back from a finite stage. -/
theorem fourierAffineSubalgebra_surfaceLimit [IsSepClosed K] [NeZero (2 : K)]
    (tr : Algebra.trdeg K B ≤ 2) (s : Finset B)
    (F : Sheaf (Spec (.of (stage s))).smallEtaleTopology AddCommGrpCat.{1})
    (a q : ℕ) (ann : 2^a • 𝟙 F = 0) (high : 2 < q) :
    Subsingleton (Sheaf.H.{1} ((etaleAbelianInverseImage.{0,0}
      (Spec.map (CommRingCat.ofHom (stage s).val.toRingHom))).obj F) q) :=
  fourierAffineSubalgebra_geometricLimit K B fourierGeometricAffineBound_two tr s F a q ann high

omit [Nontrivial B] in
/-- A map from a finite type k-algebra to B factors through a finitely
generated K-subalgebra whenever the k-algebra structures agree. -/
theorem fourierAffineSubalgebra_finiteFactor {k A : Type} [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [Algebra k K] [Algebra k B] [IsScalarTower k K B]
    (g : A →ₐ[k] B) : ∃ (s : Finset B) (u : A →+* (stage s)), (stage s).val.toRingHom.comp u = g.toRingHom := by
  classical
  obtain ⟨t, ht⟩ := (inferInstance : Algebra.FiniteType k A).out
  let s := t.image g
  let C := (stage s).restrictScalars k
  have contain : Algebra.adjoin k (t : Set A) ≤ C.comap g := by
    apply Algebra.adjoin_le
    intro x hx
    exact Algebra.subset_adjoin (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
  rw [ht] at contain
  let u := g.codRestrict C (fun x ↦ contain (show x ∈ (⊤ : Subalgebra k A) from trivial))
  exact ⟨s,u.toRingHom,rfl⟩

/-- Pullback from any finite type k-model vanishes above the given geometric affine
bound d on an algebra of transcendence degree at most d over a separably closed
extension of k, for abelian coefficients annihilated by a power of two. -/
theorem fourierAffineSubalgebra_geometricPullback {d : ℕ} (geom : FourierGeometricAffineBound d) [IsSepClosed K] [NeZero (2 : K)]
    {k A : Type} [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    [Algebra k K] [Algebra k B] [IsScalarTower k K B] (g : A →ₐ[k] B)
    (tr : Algebra.trdeg K B ≤ d) (F : Sheaf (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{1})
    (a q : ℕ) (ann : 2^a • 𝟙 F = 0) (high : d < q) :
    Subsingleton (Sheaf.H.{1} ((etaleAbelianInverseImage.{0,0}
      (Spec.map (CommRingCat.ofHom g.toRingHom))).obj F) q) := by
  obtain ⟨s,u,eq⟩ := fourierAffineSubalgebra_finiteFactor K B g
  let i := Spec.map (CommRingCat.ofHom (stage s).val.toRingHom)
  let f := Spec.map (CommRingCat.ofHom u)
  have comp : i ≫ f = Spec.map (CommRingCat.ofHom g.toRingHom) := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext eq)
  let P := etaleAbelianInverseImage.{0,0} f
  have := etaleAbelianInverseImage_additive.{0,0} f
  have van := fourierAffineSubalgebra_geometricLimit K B geom tr s (P.obj F) a q (coefficientAnnihilator_map P ann) high
  let e := (etaleAbelianInverseImageCompIso'.{0,0} i f _ comp.symm).app F
  exact ((Sheaf.functorH.{1} _ q).mapIso e).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.2 van

/-- Pullback from any finite type k-model vanishes above degree two on an
affine algebra of transcendence degree at most two over a separably closed
extension of k, for abelian coefficients annihilated by a power of two. -/
theorem fourierAffineSubalgebra_surfacePullback [IsSepClosed K] [NeZero (2 : K)]
    {k A : Type} [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    [Algebra k K] [Algebra k B] [IsScalarTower k K B] (g : A →ₐ[k] B)
    (tr : Algebra.trdeg K B ≤ 2) (F : Sheaf (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{1})
    (a q : ℕ) (ann : 2^a • 𝟙 F = 0) (high : 2 < q) :
    Subsingleton (Sheaf.H.{1} ((etaleAbelianInverseImage.{0,0}
      (Spec.map (CommRingCat.ofHom g.toRingHom))).obj F) q) :=
  fourierAffineSubalgebra_geometricPullback K B fourierGeometricAffineBound_two g tr F a q ann high

end DimensionGrowth
