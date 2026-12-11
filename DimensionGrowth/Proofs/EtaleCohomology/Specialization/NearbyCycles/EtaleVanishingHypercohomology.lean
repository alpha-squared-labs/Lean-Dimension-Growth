/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyAffineDimension
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-! Passage from the support bounds of SGA 7 I, Exp. I, 4.2 to the
hypercohomology bound in Corollary 4.3. The finite truncation filtration
uses the actual cohomology sheaves of the vanishing-cycle complex. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open HomologicalComplex DerivedCategory AlgebraicGeometry
namespace DimensionGrowth.EtaleNearbyCycles
set_option quotPrecheck false
open DimensionGrowth.EtaleCompactSections
universe v u w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- A complex supported in just degree q represents its own q-th cohomology in that degree. -/
private def singleCohomologyIso (K : CochainComplex C ℤ) (q : ℤ) [K.IsGE q] [K.IsLE q] :
    Q.obj K ≅ (singleFunctor C q).obj (K.homology q) := by
  apply Classical.choice
  obtain ⟨B,⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE (Q.obj K) q
  let b : K.homology q ≅ B := ((homologyFunctorFactors C q).app K).symm ≪≫
    (DerivedCategory.homologyFunctor C q).mapIso e ≪≫ (singleFunctorCompHomologyFunctorIso C q).app B
  exact ⟨e ≪≫ (singleFunctor C q).mapIso b.symm⟩

/-- Vanishing on one diagonal of the cohomology-sheaf filtration suffices for
vanishing on the whole bounded complex, without degeneration assumptions. -/
theorem bounded_hom_vanishing (A : DerivedCategory C) (a : ℤ) (l : ℕ) (K : CochainComplex C ℤ)
    [K.IsGE a] [K.IsLE (a+l)]
    (diagonal : ∀ q : ℤ, a ≤ q → q ≤ a+l → Subsingleton (A ⟶ (singleFunctor C q).obj (K.homology q))) :
    Subsingleton (A ⟶ Q.obj K) := by
  induction l generalizing K with
  | zero =>
    have : K.IsLE a := by simpa using ‹K.IsLE (a+↑(0:ℕ))›
    exact (singleCohomologyIso K a).homToEquiv.subsingleton_congr.mpr (diagonal a le_rfl (by simp))
  | succ l ih =>
    let b : ℤ := a+l
    let q : ℤ := b+1
    have hq : q = a+↑(l+1) := by dsimp [q,b]; omega
    have : K.IsLE q := hq ▸ ‹K.IsLE (a+↑(l+1))›
    have leftIso (j : ℤ) (hj : j ≤ b) : (K.truncLE b).homology j ≅ K.homology j := by
      have := K.quasiIsoAt_ιTruncLE b j hj
      exact asIso (homologyMap (K.ιTruncLE b) j)
    have rightIso (j : ℤ) (hj : q ≤ j) : K.homology j ≅ (K.truncGE q).homology j := by
      have := K.quasiIsoAt_πTruncGE q j hj
      exact asIso (homologyMap (K.πTruncGE q) j)
    have : (K.truncLE b).IsGE a := (CochainComplex.isGE_iff _ _).mpr fun j hj ↦
      (exactAt_iff_isZero_homology ..).mpr ((K.isZero_of_isGE a j hj).of_iso (leftIso j (by dsimp [b]; omega)))
    have : (K.truncGE q).IsLE q := (CochainComplex.isLE_iff _ _).mpr fun j hj ↦
      (exactAt_iff_isZero_homology ..).mpr ((K.isZero_of_isLE q j hj).of_iso (rightIso j hj.le).symm)
    have hl := ih (K.truncLE b) fun j aj jb ↦
      ((singleFunctor C j).mapIso (leftIso j jb)).homToEquiv.subsingleton_congr.mpr (diagonal j aj (by omega))
    let T := triangleOfSES (K.shortComplexTruncLE_shortExact b)
    let e : T.obj₃ ≅ (singleFunctor C q).obj (K.homology q) :=
      asIso (Q.map (K.shortComplexTruncLEX₃ToTruncGE b q rfl)) ≪≫ singleCohomologyIso _ q ≪≫
        (singleFunctor C q).mapIso (rightIso q le_rfl).symm
    have hr : Subsingleton (A ⟶ T.obj₃) := e.homToEquiv.subsingleton_congr.mpr (diagonal q (by omega) hq.le)
    suffices ∀ f : A ⟶ T.obj₂, f = 0 from ⟨fun f g ↦ (this f).trans (this g).symm⟩
    intro f
    obtain ⟨g,rfl⟩ := Triangle.coyoneda_exact₂ T (triangleOfSES_distinguished _) f (hr.elim _ _)
    rw [hl.elim g 0, zero_comp]

/-- The diagonal entry with total degree m and sheaf degree q is ordinary
Ext in degree p=m−q. -/
private def diagonalExt [HasExt.{w} C] (A B : C) (m q : ℤ) (p : ℕ) (eqm : q+p=m) :
    ((singleFunctor C m).obj A ⟶ (singleFunctor C q).obj B) ≃ Abelian.Ext.{w} A B p := by
  let s := singleFunctors C
  let e := ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor (DerivedCategory C) m)).homEquiv
    (X := (singleFunctor C m).obj A) (Y := (singleFunctor C q).obj B))
  let source := (s.shiftIso m 0 m (by simp)).app A
  let target := (s.shiftIso m (-(p:ℤ)) q (by omega)).app B ≪≫
    ((s.shiftIso (p:ℤ) (-(p:ℤ)) 0 (by simp)).app B).symm
  exact (e.trans (Iso.homCongr source target)).trans Abelian.Ext.homEquiv.symm

variable {R : Type} [CommRing R] {X U Z : Scheme.{0}} (j : U ⟶ X) (i : Z ⟶ X)
  (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
local notation "Sh" => Sheaf Z.smallEtaleTopology (ModuleCat.{0} R)
local notation "Λ" => (constantSheaf Z.smallEtaleTopology (ModuleCat.{0} R)).obj (ModuleCat.of R R)

theorem vanishing_strictlyGE : (vanishing j i F).IsStrictlyGE (-1) := by
  apply (CochainComplex.isStrictlyGE_iff _ _).mpr
  intro q hq
  apply (CochainComplex.mappingCone.isZero_X_iff _ q).mpr
  constructor
  · exact isZero_single_obj_X _ _ _ _ (by omega)
  · let G := arithmeticPullback j (ModuleCat.{0} R)
    let K := EtaleSpecialization.directImageComplex j (G.obj F)
    have : K.IsStrictlyGE 0 := by unfold K EtaleSpecialization.directImageComplex; infer_instance
    exact (arithmeticPullback i (ModuleCat.{0} R)).map_isZero (K.isZero_of_isStrictlyGE 0 q (by omega))

/-- Dimension of support in the sense of SGA 4 XIV: every nonzero
geometric stalk lies at a point whose closure has the indicated dimension bound.
A negative bound includes only the zero sheaf. -/
def supportDimLE (G : Sh) (r : ℤ) : Prop :=
  ∀ x : Z, ¬ IsZero ((Scheme.pointSmallEtale (EtaleCompactSections.geometricPoint x)).sheafFiber.obj G) →
    ∃ k : ℕ, topologicalKrullDim (closure ({x} : Set Z)) ≤ k ∧ (k:ℤ) ≤ r

theorem zero_of_supportDimLE_neg {G : Sh} {r : ℤ} (bounded : supportDimLE G r) (neg : r < 0) :
    IsZero G := by
  apply EtaleLinearHom.geometricStalks_conservative.isZero_iff.mpr
  intro x
  by_contra h
  obtain ⟨k,_,hk⟩ := bounded x h
  omega

/-- Local acyclicity away from a closed subset bounds the dimensions of
all points of the support by the dimension of that subset. -/
theorem supportDimLE_of_closed (G : Sh) (D : Set Z) (closed : IsClosed D) (d : ℕ)
    (dim : topologicalKrullDim D ≤ d)
    (off : ∀ x : Z, x ∉ D →
      IsZero ((Scheme.pointSmallEtale (EtaleCompactSections.geometricPoint x)).sheafFiber.obj G)) :
    supportDimLE G d := by
  intro x nonzero
  have mem : x ∈ D := by by_contra h; exact nonzero (off x h)
  have incl : closure ({x} : Set Z) ⊆ D := closure_minimal (Set.singleton_subset_iff.mpr mem) closed
  exact ⟨d, (Topology.IsEmbedding.inclusion incl).isInducing.topologicalKrullDim_le.trans dim,le_rfl⟩

/-- In positive degrees the sharper stalk bound for nearby cycles passes
unchanged to vanishing cycles. -/
theorem positive_support_of_nearby (q : ℕ) (pos : 0 < q) (r : ℤ)
    (bound : supportDimLE ((nearby j i F).homology q) r) :
    supportDimLE ((vanishing j i F).homology q) r := by
  have := positive_comparison j i F (q:ℤ) (by exact_mod_cast pos)
  let e := asIso (homologyMap (CochainComplex.mappingCone.inr (specialization j i F)) (q:ℤ))
  intro x nonzero
  let P := Scheme.pointSmallEtale (EtaleCompactSections.geometricPoint x)
  exact bound x (fun z ↦ nonzero (z.of_iso (P.sheafFiber.mapIso e).symm))

attribute [local instance] HasDerivedCategory.standard HasExt.standard

/-- SGA 7 I, 4.3: the local support estimates and the étale cohomological
dimension bound 2 dim(support) imply the global bound n+d on RΦ.
The group is hypercohomology, represented by the shifted constant rank-one
module in the derived category of the actual special fibre. -/
theorem vanishing_hypercohomology_of_support (n : ℕ) (d m : ℤ) (hd : -1 ≤ d) (hm : (n:ℤ)+d < m)
    (localBound : ∀ q : ℤ, -1 ≤ q → supportDimLE ((vanishing j i F).homology q) ((n:ℤ)-q))
    (singular : ∀ q : ℤ, -1 ≤ q → supportDimLE ((vanishing j i F).homology q) d)
    (cd : ∀ (q : ℤ) (r p : ℕ), supportDimLE ((vanishing j i F).homology q) r → 2*r < p →
      Subsingleton (Abelian.Ext Λ ((vanishing j i F).homology q) p)) :
    Subsingleton ((singleFunctor Sh m).obj Λ ⟶ Q.obj (vanishing j i F)) := by
  let K := vanishing j i F
  have : K.IsStrictlyGE (-1) := vanishing_strictlyGE j i F
  have : K.IsLE (-1+↑(n+1)) := (CochainComplex.isLE_iff _ _).mpr fun q hq ↦
    (exactAt_iff_isZero_homology ..).mpr (zero_of_supportDimLE_neg (localBound q (by omega)) (by omega))
  apply bounded_hom_vanishing _ (-1) (n+1) K
  intro q hlow hhigh
  let r := min d ((n:ℤ)-q)
  have dim : supportDimLE (K.homology q) r := by
    rcases le_total d ((n:ℤ)-q) with h | h
    · simpa [r,min_eq_left h] using singular q hlow
    · simpa [r,min_eq_right h] using localBound q hlow
  by_cases hr : r < 0
  · exact ⟨fun _ _ ↦ ((singleFunctor Sh q).map_isZero (zero_of_supportDimLE_neg dim hr)).eq_of_tgt _ _⟩
  · have r1 := min_le_left d ((n:ℤ)-q)
    have r2 := min_le_right d ((n:ℤ)-q)
    have hrt : (r.toNat : ℤ) = r := Int.toNat_of_nonneg (by omega)
    let p := (m-q).toNat
    have hp : (p:ℤ) = m-q := Int.toNat_of_nonneg (by omega)
    exact (diagonalExt Λ _ m q p (by omega)).subsingleton_congr.mpr
      (cd q r.toNat p (hrt ▸ dim) (by dsimp [r] at *; omega))

/-- Specialization on the hypercohomology of the special fibre, before
the proper-base-change identifications with the two fibres of Rf_*. -/
def globalSpecialization (m : ℤ)
    (h : (singleFunctor Sh m).obj Λ ⟶ Q.obj ((CochainComplex.singleFunctor Sh 0).obj
      ((arithmeticPullback i (ModuleCat.{0} R)).obj F))) :
    (singleFunctor Sh m).obj Λ ⟶ Q.obj (nearby j i F) :=
  h ≫ Q.map (specialization j i F)

/-- The cokernel in the critical degree and the kernel in the next
degree are both controlled by the very same hypercohomology group. -/
theorem globalSpecialization_epi_mono (m : ℤ)
    (zero : Subsingleton ((singleFunctor Sh m).obj Λ ⟶ Q.obj (vanishing j i F))) :
    Function.Surjective (globalSpecialization j i F m) ∧
      Function.Injective (globalSpecialization j i F (m+1)) := by
  let T := Q.mapTriangle.obj (CochainComplex.mappingCone.triangle (specialization j i F))
  have hT := mappingCone_triangle_distinguished (specialization j i F)
  constructor
  · intro y
    obtain ⟨x,hx⟩ := Triangle.coyoneda_exact₂ T hT y (zero.elim _ _)
    exact ⟨x,hx.symm⟩
  · intro x y hxy
    let f := x-y
    have hf : f ≫ T.mor₁ = 0 := by
      change x ≫ T.mor₁ = y ≫ T.mor₁ at hxy
      exact (Preadditive.sub_comp x y T.mor₁).trans (sub_eq_zero.mpr hxy)
    let e := ((singleFunctors Sh).shiftIso 1 m (m+1) (by omega)).app Λ
    let g := e.inv ≫ f⟦(1:ℤ)⟧'
    have hg : g ≫ T.mor₁⟦(1:ℤ)⟧' = 0 := by
      dsimp only [g]
      rw [Category.assoc, ← Functor.map_comp, hf, Functor.map_zero, comp_zero]
    obtain ⟨v,hv⟩ := Triangle.coyoneda_exact₁ T hT g hg
    have hz : Subsingleton (((singleFunctors Sh).functor m).obj Λ ⟶ T.obj₃) := zero
    have gz : g = 0 := hv.trans ((congrArg (· ≫ T.mor₃) (hz.elim v 0)).trans (zero_comp))
    have fz : f = 0 := (shiftFunctor _ (1:ℤ)).map_injective (by
      rw [Functor.map_zero, ← cancel_epi e.inv,comp_zero]; exact gz)
    exact sub_eq_zero.mp fz

/-- The numerical bounds of SGA 7 I, 4.3 on global specialization.
A singular locus of dimension −1 (the empty case) is allowed. -/
theorem globalSpecialization_range_of_support (n : ℕ) (d : ℤ) (hd : -1 ≤ d)
    (localBound : ∀ q : ℤ, -1 ≤ q → supportDimLE ((vanishing j i F).homology q) ((n:ℤ)-q))
    (singular : ∀ q : ℤ, -1 ≤ q → supportDimLE ((vanishing j i F).homology q) d)
    (cd : ∀ (q : ℤ) (r p : ℕ), supportDimLE ((vanishing j i F).homology q) r → 2*r < p →
      Subsingleton (Abelian.Ext Λ ((vanishing j i F).homology q) p)) :
    Function.Surjective (globalSpecialization j i F (n+d+1)) ∧
      ∀ m : ℤ, n+d+1 < m → Function.Bijective (globalSpecialization j i F m) := by
  have range (m : ℤ) (hm : (n:ℤ)+d < m) := globalSpecialization_epi_mono j i F m
    (vanishing_hypercohomology_of_support j i F n d m hd hm localBound singular cd)
  refine ⟨(range _ (by omega)).1,fun m hm ↦ ⟨?_,(range m (by omega)).1⟩⟩
  exact (congrArg (fun t : ℤ ↦ Function.Injective (globalSpecialization j i F t))
    (sub_add_cancel m 1)).mp (range (m-1) (by omega)).2

end DimensionGrowth.EtaleNearbyCycles
