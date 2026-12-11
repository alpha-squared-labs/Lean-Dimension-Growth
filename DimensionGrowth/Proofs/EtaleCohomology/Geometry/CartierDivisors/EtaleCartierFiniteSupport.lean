/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtalePunctureCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactSectionVanishing
public import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.CategoryTheory.Sites.EpiMono

/-! Finite affine étale covers and finite-support skyscraper coefficients
in the global degree-one calculation for Cartier divisors. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}}
local notation "B" => baseObject X
local notation "J" => X.smallEtaleTopology
local notation "Ab" => AddCommGrpCat.{0}

/-- Construct the small coproduct by sheafification of the presheaf coproduct. -/
theorem etaleAbelianCoproduct {κ : Type} (V : κ → Sheaf X.smallEtaleTopology AddCommGrpCat.{0}) :
    HasCoproduct V :=
  (Sheaf.instHasColimitsOfShape («J» := X.smallEtaleTopology) («D» := AddCommGrpCat.{0})
    (K := Discrete κ)).has_colimit (Discrete.functor V)

attribute [local instance] etaleAbelianCoproduct

/-- Every cover of a quasi-compact base in its small étale site
contains a finite jointly surjective family of affine test objects. -/
theorem finiteAffineEtaleRefinement [CompactSpace X] (D : Sieve B) (cover : D ∈ J B) :
    ∃ (s : Finset X) (V : s → X.Etale),
      (∀ i, IsAffine (V i).left) ∧ (∀ i, D (toBase (V i))) ∧
      Sieve.ofArrows V (fun i ↦ toBase (V i)) ∈ J B := by
  classical
  have affineAt (x : X) : ∃ (V : X.Etale), IsAffine V.left ∧ D (toBase V) ∧ x ∈ Set.range V.hom := by
    obtain ⟨W,g,w,hg,hx⟩ := (covering_iff _).mp cover x
    obtain rfl := eq_toBase g
    let a := W.left.affineCover.f (W.left.affineCover.idx w)
    let V := Scheme.Etale.mk (a ≫ W.hom)
    let j : V ⟶ W := MorphismProperty.Over.homMk a
    obtain ⟨v,hv⟩ := W.left.affineCover.covers w
    exact ⟨V,inferInstanceAs (IsAffine (W.left.affineCover.X _)),by
      rw [← eq_toBase (j ≫ toBase W)]
      exact D.downward_closed hg j,
      v,(Scheme.Hom.comp_apply a W.hom v).trans ((congrArg W.hom hv).trans hx)⟩
  choose V affine mem covered using affineAt
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ Set.range (V x).hom)
    (fun x ↦ (V x).hom.isOpenMap.isOpen_range) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x,covered x⟩)
  refine ⟨s,fun i ↦ V i.val,fun i ↦ affine i.val,fun i ↦ mem i.val,(covering_iff _).mpr ?_⟩
  intro x
  obtain ⟨i,hi,v,hv⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact ⟨V i,toBase (V i),v,Sieve.ofArrows_mk _ _ (⟨i,hi⟩ : s),hv⟩

/-- Finite coproducts of skyscraper coefficients on the actual small
étale site are acyclic, in their coproduct presentation. -/
theorem finiteSkyscraperSum_positiveCohomology {ι : Type} [Finite ι]
    (point : ι → GrothendieckTopology.Point.{0} J) (A : ι → Ab) (n : ℕ) :
    Subsingleton (Sheaf.H.{0} (∐ fun i ↦ (point i).skyscraperSheaf (A i)) (n+1)) := by
  let := Fintype.ofFinite ι
  let V := fun i ↦ (point i).skyscraperSheaf (A i)
  have : HasBiproduct V := HasBiproduct.of_hasProduct V
  let iso := (Sheaf.functorH.{0} J (n+1)).mapIso (biproductIso V).symm
  have : Subsingleton ↑((Sheaf.functorH.{0} J (n+1)).obj (∏ᶜ V)) :=
    boundaryProduct_positiveCohomology point A n
  exact ((ConcreteCategory.isIso_iff_bijective iso.hom).mp inferInstance).injective.subsingleton

/-- A section of a quotient lifts globally if its local lifts on a
cover agree modulo one acyclic subobject of the kernel. In particular
the subobject may be a finite sum of closed-point skyscrapers. -/
theorem lift_of_compatible_modulo_acyclic {D I T : Sheaf J Ab}
    (d : D ⟶ I) (a : T ⟶ D) [Mono d] [Mono a]
    (van : Subsingleton (Sheaf.H.{0} T 1))
    {ι : Type} (V : ι → X.Etale) (cover : Sieve.ofArrows V (fun i ↦ toBase (V i)) ∈ J B)
    (z : (cokernel d).obj.obj (op B)) (y : ∀ i, I.obj.obj (op (V i)))
    (lifts : ∀ i, (cokernel.π d).hom.app _ (y i) = (cokernel d).obj.map (toBase (V i)).op z)
    (agree : Presieve.Arrows.Compatible ((cokernel (a ≫ d)).obj ⋙ forget Ab)
      (fun i ↦ toBase (V i)) (fun i ↦ (cokernel.π (a ≫ d)).hom.app _ (y i))) :
    ∃ t : I.obj.obj (op B), (cokernel.π d).hom.app _ t = z := by
  let P := cokernel (a ≫ d)
  let π := cokernel.π (a ≫ d)
  let q := cokernel.π d
  let k : P ⟶ cokernel d := cokernel.desc _ q (by simp [q])
  have factor : π ≫ k = q := cokernel.π_desc ..
  let hP := (isSheaf_iff_isSheaf_of_type J _).mp ((sheafCompose J (forget Ab)).obj P).property
  obtain ⟨r,hr,_⟩ := (Presieve.isSheafFor_arrows_iff _ _).mp (hP.isSheafFor _ cover) _ agree
  let term : IsTerminal B := IsTerminal.ofUniqueHom (fun U ↦ toBase U) (fun _ h ↦ eq_toBase h)
  have onto := Sheaf.H.map_g_surjective (TauCeti.cokernelSequence_shortExact (a ≫ d)) 0 1 rfl van
  obtain ⟨w,hw⟩ := onto ((Sheaf.H.equiv₀ P term).symm r)
  let t := Sheaf.H.equiv₀ I term w
  have ht : π.hom.app _ t = r := (Sheaf.H.equiv₀_naturality term π w).trans
    ((congrArg (Sheaf.H.equiv₀ P term) hw).trans (AddEquiv.apply_symm_apply _ _))
  have sec (U : X.Etaleᵒᵖ) (v : I.obj.obj U) : k.hom.app U (π.hom.app U v) = q.hom.app U v :=
    congrArg (fun m : I ⟶ cokernel d ↦ m.hom.app U v) factor
  let hQ := (isSheaf_iff_isSheaf_of_type J _).mp ((sheafCompose J (forget Ab)).obj (cokernel d)).property
  let unique := (Presieve.isSheafFor_arrows_iff _ _).mp (hQ.isSheafFor _ cover)
  have forms := unique (fun i ↦ (cokernel d).obj.map (toBase (V i)).op z) (by
    intro i j W l m eq
    change (cokernel d).obj.map l.op ((cokernel d).obj.map _ z) =
      (cokernel d).obj.map m.op ((cokernel d).obj.map _ z)
    simp only [← Functor.map_comp_apply, ← op_comp, eq])
  refine ⟨t,forms.unique ?_ (fun _ ↦ rfl)⟩
  intro i
  change (cokernel d).obj.map (toBase (V i)).op (q.hom.app _ t) = _
  rw [← sec,ht, ← k.hom.naturality_apply]
  exact (congrArg (k.hom.app _) (hr i)).trans ((sec _ _).trans (lifts i))

/-- To prove that H¹ of a sheaf on a quasi-compact scheme vanishes, it
suffices to bound the differences of local lifts on finite affine
étale covers inside a single subobject with vanishing H¹. -/
theorem H1_vanishes_of_finiteAffineSupport [CompactSpace X] (D : Sheaf J Ab)
    (bound : ∀ (s : Finset X) (V : s → X.Etale) (_ : ∀ i, IsAffine (V i).left)
      (_ : Sieve.ofArrows V (fun i ↦ toBase (V i)) ∈ J B)
      (z : (cokernel (Injective.ι D)).obj.obj (op B)) (y : ∀ i, (Injective.under D).obj.obj (op (V i)))
      (_ : ∀ i, (cokernel.π (Injective.ι D)).hom.app _ (y i) =
        (cokernel (Injective.ι D)).obj.map (toBase (V i)).op z),
      ∃ (T : Sheaf J Ab) (a : T ⟶ D), Mono a ∧ Subsingleton (Sheaf.H.{0} T 1) ∧
        Presieve.Arrows.Compatible ((cokernel (a ≫ Injective.ι D)).obj ⋙ forget Ab)
          (fun i ↦ toBase (V i)) (fun i ↦ (cokernel.π (a ≫ Injective.ι D)).hom.app _ (y i))) :
    Subsingleton (Sheaf.H.{0} D 1) := by
  let d := Injective.ι D
  let S := ShortComplex.cokernelSequence d
  have hS : S.ShortExact := TauCeti.cokernelSequence_shortExact d
  let term : IsTerminal B := IsTerminal.ofUniqueHom (fun U ↦ toBase U) (fun _ h ↦ eq_toBase h)
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨r,rfl⟩ := Sheaf.H.δ_surjective hS 0 1 rfl
    (inferInstanceAs (Subsingleton (Sheaf.H.{0} (Injective.under D) 1))) x
  let z := Sheaf.H.equiv₀ S.X₃ term r
  let cov := Presheaf.imageSieve S.g.hom z
  have : Epi S.g := hS.epi_g
  have : Sheaf.IsLocallySurjective S.g := (Sheaf.isLocallySurjective_iff_epi' (φ := S.g)).mpr inferInstance
  obtain ⟨s,V,affine,mem,cover⟩ := finiteAffineEtaleRefinement cov (Presheaf.imageSieve_mem J S.g.hom z)
  choose y hy using mem
  obtain ⟨T,a,ma,van,agree⟩ := bound s V affine cover z y hy
  obtain ⟨w,hw⟩ := lift_of_compatible_modulo_acyclic d a van V cover z y hy agree
  apply (Sheaf.H.exact_map_δ hS 0 1 rfl r).mpr
  refine ⟨(Sheaf.H.equiv₀ S.X₂ term).symm w,?_⟩
  apply (Sheaf.H.equiv₀ S.X₃ term).injective
  rw [← Sheaf.H.equiv₀_naturality, AddEquiv.apply_symm_apply]
  exact hw

end DimensionGrowth.EtaleCompactSections
