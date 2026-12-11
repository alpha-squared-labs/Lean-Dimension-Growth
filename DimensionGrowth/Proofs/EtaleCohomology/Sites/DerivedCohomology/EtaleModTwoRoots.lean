/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.EtaleCurveKummer

/-! When 2 is invertible, the two Kummer roots give the actual constant
abelian sheaf on the small étale site. A section of the roots sheaf can
choose different signs on different connected components. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections

def signValue (R : Type) [CommRing R] (c : ZMod 2) : R :=
  if c = 0 then 1 else -1

private theorem signValue_map {R T : Type} [CommRing R] [CommRing T]
    (f : R →+* T) (c : ZMod 2) : f (signValue R c) = signValue T c := by
  by_cases h : c = 0 <;> simp [signValue,h]

def binaryRoot (R : Type) [CommRing R] (c : ZMod 2) : rootsOfUnity 2 R :=
  rootsOfUnity.mkOfPowEq (signValue R c) (by by_cases h : c = 0 <;> simp [signValue,h])

def binaryRootHom (R : Type) [CommRing R] : ZMod 2 →+ Additive (rootsOfUnity 2 R) where
  toFun c := Additive.ofMul (binaryRoot R c)
  map_zero' := rootsOfUnity.coe_injective (by change signValue R 0 = 1; simp [signValue])
  map_add' a b := by
    apply rootsOfUnity.coe_injective
    change signValue R (a+b) = signValue R a * signValue R b
    have cases₂ : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    have one : (1+1:ZMod 2) = 0 := by decide
    rcases cases₂ a with rfl | rfl <;> rcases cases₂ b with rfl | rfl <;> simp [signValue,one]

variable (S : Scheme.{0})
local notation "J" => S.smallEtaleTopology
set_option quotPrecheck false in
local notation "Ab" => AddCommGrpCat.{0}
set_option quotPrecheck false in
local notation "F" => (Functor.const S.Etaleᵒᵖ).obj (AddCommGrpCat.of (ZMod 2))

def constantSignToRoots : F ⟶ (etaleRoots S 2).obj where
  app U := AddCommGrpCat.ofHom (binaryRootHom Γ(U.unop.left,⊤))
  naturality {U V} f := by
    apply AddCommGrpCat.ext
    intro c
    refine Eq.trans ?_ (Scheme.mu_map_apply S 2 ((Scheme.Etale.forget S).map f.unop)
      (Additive.ofMul (binaryRoot _ c))).symm
    apply rootsOfUnity.coe_injective
    exact (signValue_map f.unop.left.appTop.hom c).symm

private theorem localSign {R : Type} [CommRing R] [IsLocalRing R] (two : IsUnit (2:R)) (a : R)
    (square : a^2 = 1) : ∃ c : ZMod 2, a = signValue R c := by
  have unit : IsUnit ((1-a)+(a+1)) := by rwa [show (1-a)+(a+1) = 2 by ring]
  have prod : (1-a)*(a+1) = 0 := by linear_combination -square
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add unit with h | h
  · have vanish : a+1 = 0 := h.mul_left_cancel (by simpa using prod)
    exact ⟨1, by simpa [signValue] using eq_neg_of_add_eq_zero_left vanish⟩
  · have vanish : 1-a = 0 := h.mul_right_cancel (by simpa using prod)
    exact ⟨0, by simpa [signValue] using (sub_eq_zero.mp vanish).symm⟩

private theorem signOpen (X : Scheme.{0}) (two : IsUnit (2 : Γ(X,⊤)))
    (a : Γ(X,⊤)) (square : a^2 = 1) (x : X) :
    ∃ (V : X.Opens) (_ : x ∈ V) (c : ZMod 2), V.ι.appTop a = signValue Γ(V.toScheme,⊤) c := by
  let g := (X.presheaf.germ ⊤ x trivial).hom
  have two' : IsUnit (2 : X.presheaf.stalk x) := (map_ofNat g 2) ▸ two.map g
  obtain ⟨c,hc⟩ := localSign two' (g a) (by rw [← map_pow,square,map_one])
  obtain ⟨V,hx,i,j,h⟩ := X.presheaf.germ_eq x trivial trivial a (signValue Γ(X,⊤) c)
    (hc.trans (signValue_map g c).symm)
  have same : i = j := Subsingleton.elim _ _
  subst j
  let W : X.Opens := V
  refine ⟨W,hx,c,?_⟩
  have res : W.ι.appTop = X.presheaf.map i.op ≫ W.topIso.inv := by
    rw [AlgebraicGeometry.Scheme.Opens.ι_appTop]
    change X.presheaf.map _ = X.presheaf.map i.op ≫ X.presheaf.map _
    rw [← Functor.map_comp]
    exact congrArg X.presheaf.map (Subsingleton.elim _ _)
  have eq : W.ι.appTop a = W.ι.appTop (signValue Γ(X,⊤) c) := by
    rw [res]
    exact congrArg W.topIso.inv h
  exact eq.trans (signValue_map W.ι.appTop.hom c)

/-- At geometric precision two the two constant elements exhaust all
étale sections locally, even at nonnormal or nonreduced test schemes. -/
theorem constantSign_locallyBijective (two : IsUnit (2 : Γ(S,⊤))) :
    (J).W (constantSignToRoots S) := by
  apply ((J).W_iff_isLocallyBijective _).mpr
  constructor
  · constructor
    intro U c d same
    change ZMod 2 at c d
    apply (covering_iff _).mpr
    intro x
    have val : signValue Γ(U.unop.left,⊤) c = signValue Γ(U.unop.left,⊤) d :=
      congrArg (fun z : Additive (rootsOfUnity 2 Γ(U.unop.left,⊤)) ↦ z.toMul.val.val) same
    let g := (U.unop.left.presheaf.germ ⊤ x trivial).hom
    let u := g.comp U.unop.hom.appTop.hom
    have unit : IsUnit (2 : U.unop.left.presheaf.stalk x) := (map_ofNat u 2) ▸ two.map u
    have hv := (signValue_map g c).symm.trans ((congrArg g val).trans (signValue_map g d))
    have cd : c = d := by
      have cases₂ : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
      rcases cases₂ c with rfl | rfl <;> rcases cases₂ d with rfl | rfl <;> try rfl
      all_goals
        simp [signValue] at hv
        exact (unit.ne_zero (by first | linear_combination hv | linear_combination -hv)).elim
    subst d
    exact ⟨_,𝟙 _,x,rfl,rfl⟩
  · constructor
    intro U a
    change Additive (rootsOfUnity 2 Γ(U.left,⊤)) at a
    apply (covering_iff _).mpr
    intro x
    have unit : IsUnit (2 : Γ(U.left,⊤)) := (map_ofNat U.hom.appTop.hom 2) ▸ two.map U.hom.appTop.hom
    obtain ⟨V,hx,c,h⟩ := signOpen U.left unit a.toMul.val.val
      ((mem_rootsOfUnity' _ _).mp a.toMul.prop) x
    let W := Scheme.Etale.mk (V.ι ≫ U.hom)
    let f : W ⟶ U := MorphismProperty.Over.homMk V.ι rfl
    refine ⟨W,f,⟨x,hx⟩,⟨c,?_⟩,rfl⟩
    refine Eq.trans ?_ (Scheme.mu_map_apply S 2 ((Scheme.Etale.forget S).map f) a).symm
    apply rootsOfUnity.coe_injective
    exact h.symm

/-- Finite constant coefficients on the complete curve in the same
category as the Kummer boundary. -/
def etaleModTwoRootsIso (two : IsUnit (2 : Γ(S,⊤))) :
    (constantSheaf J Ab).obj (AddCommGrpCat.of (ZMod 2)) ≅ etaleRoots S 2 :=
  letI := (GrothendieckTopology.W_iff _ _).mp (constantSign_locallyBijective S two)
  asIso ((presheafToSheaf J Ab).map (constantSignToRoots S)) ≪≫
    asIso ((sheafificationAdjunction J Ab).counit.app (etaleRoots S 2))

end DimensionGrowth.EtaleCompactSections
