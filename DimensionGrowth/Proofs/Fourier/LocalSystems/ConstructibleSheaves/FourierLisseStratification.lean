/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Sources
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleConstructibleStalkRank
import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseProjectionBoundary
import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveAffineDegreePieces
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! Quantitative induction for the first clause of FOURIER. On each
top-dimensional geometric component it suffices to construct one
bounded dense piece. Both the number of pieces and the complexity of
the remaining exceptional set are controlled before the field is fixed. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.Fourier

variable {k : Type} [Field k] {p : ℕ}

private theorem topPieces_boundary [IsAlgClosed k] {S : Set (Vec k p)} {d : ℕ}
    (dim : affineDim S = ↑d) (U : {C | topComponent S C d} → Set (Vec k p))
    (small : ∀ c, dimAtMost (c.val \ U c) ((d : ℤ)-1)) :
    dimAtMost (S \ ⋃ c, U c) ((d : ℤ)-1) := by
  cases d with
  | succ d =>
    rw [show ((d+1 : ℕ) : ℤ)-1 = d by omega]
    apply dimAtMost_subset (T := zeroLocus k (vanishingIdeal k S) \ ⋃ c, U c)
      (S := S \ ⋃ c, U c) (fun x hx ↦ ⟨fun f hf ↦ hf x hx.1, hx.2⟩)
    exact topComponentPieces_boundary dim U (by simpa using small)
  | zero =>
    apply Or.inl
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, out⟩
    obtain ⟨P, minP, below⟩ := Ideal.exists_minimalPrimes_le
      (show vanishingIdeal k S ≤ vanishingIdeal k ({x} : Set _) from
        fun f hf ↦ (mem_vanishingIdeal_singleton_iff x f).mpr (hf x hx))
    let C := zeroLocus k P
    have prime := minP.isPrime
    have idealC : vanishingIdeal k C = P := IsPrime.vanishingIdeal_zeroLocus _
    have xc : x ∈ C := fun f hf ↦ (mem_vanishingIdeal_singleton_iff x f).mp (below hf)
    have le : C ⊆ zeroLocus k (vanishingIdeal k S) := zeroLocus_anti_mono minP.le
    have upper : affineDim C ≤ ↑(0 : ℕ) := by
      rw [← dim, affineDim, idealC]
      exact ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective minP.le)
    obtain empty | ⟨e, dimC, cap⟩ := dimAtMost_of_affineDim_le C upper
    · exact (Set.eq_empty_iff_forall_notMem.mp empty) x xc
    have zero : e = 0 := by omega
    let c : {C | topComponent S C 0} := ⟨C, (by rw [algebraicSet,idealC]), idealC ▸ prime,
      zero ▸ dimC, le⟩
    obtain empty | ⟨_, _, imposs⟩ := small c
    · exact (Set.eq_empty_iff_forall_notMem.mp empty) x ⟨xc, fun h ↦ out (Set.mem_iUnion.mpr ⟨c,h⟩)⟩
    · omega

private def Cover (P : Set (Vec k p) → Prop) (S : Set (Vec k p)) (c : ℕ) : Prop :=
  ∃ L : List (Set (Vec k p)), L.length ≤ c ∧ (∀ x ∈ S, ∃ W ∈ L, x ∈ W) ∧
    ∀ W ∈ L, complexity W c ∧ P W

private theorem enlarge_cover {P : Set (Vec k p) → Prop} {S : Set (Vec k p)} {a b : ℕ}
    (h : Cover P S a) (le : a ≤ b) : Cover P S b := by
  obtain ⟨L, len, cov, h⟩ := h
  exact ⟨L,len.trans le,cov,fun W mem ↦ ⟨(h W mem).1.enlarge le,(h W mem).2⟩⟩

/-- A uniform cover obtained by dimension induction within a prescribed
parameter set. Only subsets of that set enter the generic-point test. -/
theorem quantitativeCoverWithin (p d a : ℕ) (budget : ℕ → ℕ) :
    ∃ B, ∀ (k : Type) [Field k] [IsAlgClosed k] (V : Set (Vec k p)) (P : Set (Vec k p) → Prop),
    (∀ (c e : ℕ) (S : Set (Vec k p)), S ⊆ V → complexity S c → affineDim S = ↑e →
      ∀ C, topComponent S C e → ∃ U, complexity U (budget c) ∧ P U ∧ dimAtMost (C \ U) ((e : ℤ)-1)) →
    ∀ S : Set (Vec k p), S ⊆ V → complexity S a → dimAtMost S ((d : ℤ)-1) →
      ∃ L : List (Set (Vec k p)), L.length ≤ B ∧ (∀ x ∈ S, ∃ W ∈ L, x ∈ W) ∧
        ∀ W ∈ L, complexity W B ∧ P W := by
  induction d generalizing a with
  | zero =>
    refine ⟨0, fun k _ _ V P _ S _ _ cap ↦ ?_⟩
    obtain empty | ⟨_,_,bad⟩ := cap
    · exact ⟨[],by simp,by simp [empty],by simp⟩
    · omega
  | succ d ih =>
    obtain ⟨N, count⟩ := FourierConstructibleCurve.minimalPrimeCount_bound a p
    let u := budget a
    obtain ⟨v, complement⟩ := constructibleComplement_bound p (p+N*u)
    let c := a+v+a*v
    have ac : a ≤ c := by dsimp [c]; omega
    obtain ⟨D, lift⟩ := ih c
    let B := N+u+D
    have dd : D ≤ B := by dsimp [B]; omega
    refine ⟨B, ?_⟩
    intro k _ _ V₀ P generic S inside cx cap
    obtain empty | ⟨e, dim, bound⟩ := cap
    · exact ⟨[],by simp,by simp [empty],by simp⟩
    by_cases full : e = d
    · subst e
      let I := {C | topComponent S C d}
      let ι : I → (vanishingIdeal k S).minimalPrimes := fun C ↦ ⟨_,topComponent_minimalPrime dim C.property⟩
      have inj : Function.Injective ι := by
        intro A B eq
        apply Subtype.ext
        rw [← A.property.1, ← B.property.1]
        exact congrArg (zeroLocus k) (congrArg Subtype.val eq)
      let : Finite (vanishingIdeal k S).minimalPrimes := ((vanishingIdeal k S).finite_minimalPrimes_of_isNoetherianRing _).to_subtype
      let : Finite I := Finite.of_injective ι inj
      let : Fintype I := Fintype.ofFinite I
      have lim : Fintype.card I ≤ N := by
        rw [← Nat.card_eq_fintype_card]
        exact (Nat.card_le_card_of_injective ι inj).trans (count k S cx)
      choose U bounded ok small using fun C : I ↦ generic a d S inside cx dim C.val C.property
      let f := (Fintype.equivFin I).symm
      let V := fun j ↦ U (f j)
      let H := ⋃ j, V j
      have union_eq : H = ⋃ i, U i := by
        ext x
        simp only [H,V,Set.mem_iUnion]
        exact ⟨fun ⟨j,h⟩ ↦ ⟨f j,h⟩, fun ⟨i,h⟩ ↦ ⟨f.symm i,by simpa using h⟩⟩
      have cu : complexity H (p+N*u) :=
        (complexity_iUnion_fin V (fun j ↦ bounded _)).enlarge (Nat.add_le_add_left (Nat.mul_le_mul_right _ lim) _)
      let Z := S \ H
      have cz : complexity Z c := cx.inter (complement k H cu)
      have low : dimAtMost Z ((d : ℤ)-1) := by simpa only [Z,union_eq] using topPieces_boundary dim U small
      obtain ⟨L,len,cov,nice⟩ := lift k V₀ P generic Z (Set.sdiff_subset.trans inside) cz low
      refine ⟨List.ofFn V ++ L, by simp only [List.length_append,List.length_ofFn]; dsimp [B]; omega, ?_, ?_⟩
      · intro x hx
        by_cases part : x ∈ H
        · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp part
          exact ⟨V j, List.mem_append_left _ (List.mem_ofFn.mpr ⟨j,rfl⟩), hj⟩
        · obtain ⟨W, hw, inside⟩ := cov x ⟨hx,part⟩
          exact ⟨W,List.mem_append_right _ hw,inside⟩
      · intro W hw
        rcases List.mem_append.mp hw with first|last
        · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp first
          exact ⟨(bounded _).enlarge (show u ≤ B by dsimp [B]; omega), ok _⟩
        · exact ⟨(nice W last).1.enlarge dd,(nice W last).2⟩
    · apply enlarge_cover _ dd
      exact lift k V₀ P generic S inside (cx.enlarge ac) (Or.inr ⟨e,dim,by omega⟩)

private theorem quantitative_cover (p d a : ℕ) (budget : ℕ → ℕ) :
    ∃ B, ∀ (k : Type) [Field k] [IsAlgClosed k] (P : Set (Vec k p) → Prop),
    (∀ (c e : ℕ) (S : Set (Vec k p)), complexity S c → affineDim S = ↑e →
      ∀ C, topComponent S C e → ∃ U, complexity U (budget c) ∧ P U ∧ dimAtMost (C \ U) ((e : ℤ)-1)) →
    ∀ S : Set (Vec k p), complexity S a → dimAtMost S ((d : ℤ)-1) → Cover P S B := by
  obtain ⟨B,cover⟩ := quantitativeCoverWithin p d a budget
  exact ⟨B,fun k _ _ P generic S cx cap ↦ cover k Set.univ P
    (fun c e T _ ↦ generic c e T) S (Set.subset_univ S) cx cap⟩

/-- Quantitative generic lissity on a single top-dimensional component
of a bounded parameter locus. Rank refers to the stalk of the same
étale realization used to express lissity. -/
def GenericLissePieces (E : EtaleData) : Prop :=
  ∀ b c : ℕ, ∃ u, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n) (ψ : AddChar k ℂ),
    ringChar k ≠ 2 → A.bounded b → ψ ≠ 1 → ∀ i e (S C : Set (Vec (Alg k) p)),
    complexity S c → affineDim S = ↑(e : ℕ) → topComponent S C e →
    ∃ U, complexity U u ∧ (E.lisse A ψ i U ∧ ∀ x ∈ U, ∀ y ∈ U, E.rank A ψ x i = E.rank A ψ y i) ∧
      dimAtMost (C \ U) ((e : ℤ)-1)

open AlgebraicGeometry CategoryTheory in
/-- A connected locally closed stratum with a finite-coefficient lisse
sheaf. The comparison uses geometric points with the original affine
coordinates and the ranks of the prescribed étale realization. -/
structure LisseStalkModel (E : EtaleData) {k : Type} [Field k] [Fintype k] {p n : ℕ}
    (A : Phase k p n) (ψ : AddChar k ℂ) (i : ℕ) (U : Set (Vec (Alg k) p)) where
  site : BigEtaleSite.{0}
  X : site.Scheme
  [connected : PreconnectedSpace X.obj]
  j : X.obj ⟶ Spec (.of (Poly (Alg k) p))
  [immersion : IsImmersion j]
  point : U → (Spec (.of (Alg k)) ⟶ X.obj)
  coordinates : ∀ z : U, point z ≫ j = Spec.map (CommRingCat.ofHom (MvPolynomial.eval z.val))
  image : ∀ (s : Spec (.of (Alg k)) ⟶ X.obj) z, s ≫ j = Spec.map (CommRingCat.ofHom (MvPolynomial.eval z)) → z ∈ U
  Λ : Type
  [field : Field Λ]
  [finite : Finite Λ]
  [residue : CharP Λ 2]
  F : Sheaf (SmallEtale.topology site X.obj X.property) (ModuleCat.{1} Λ)
  locallyConstant : @Stacks.ConstantSheaf.IsLocallyConstant _ _
    (SmallEtale.topology site X.obj X.property) (ModuleCat.{1} Λ) _
    (SmallEtale.hasWeakSheafify_over_moduleCat.{0,0,0} site Λ X) F
  lissity : E.lisse A ψ i U
  comparison : ∀ z : U, E.rank A ψ z.val i =
    EtaleStalkRank.rank site X Λ F { residueField := Alg k, hom := point z }

attribute [local instance] LisseStalkModel.connected LisseStalkModel.field

/-- Coefficient reduction on the integral local system suffices for
rank constancy throughout the connected stratum. -/
theorem LisseStalkModel.constantRank {E : EtaleData} {k : Type} [Field k] [Fintype k] {p n : ℕ}
    {A : Phase k p n} {ψ : AddChar k ℂ} {i : ℕ} {U : Set (Vec (Alg k) p)}
    (M : LisseStalkModel E A ψ i U) (x y : U) : E.rank A ψ x.val i = E.rank A ψ y.val i := by
  rw [M.comparison x,M.comparison y]
  exact EtaleStalkRank.eq_of_lisse M.site M.X M.Λ M.F M.locallyConstant _ _

def GenericLisseModels (E : EtaleData) : Prop :=
  ∀ b c : ℕ, ∃ u, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n) (ψ : AddChar k ℂ),
    ringChar k ≠ 2 → A.bounded b → ψ ≠ 1 → ∀ i e (S C : Set (Vec (Alg k) p)),
    complexity S c → affineDim S = ↑(e : ℕ) → topComponent S C e →
    ∃ U, complexity U u ∧ Nonempty (LisseStalkModel E A ψ i U) ∧ dimAtMost (C \ U) ((e : ℤ)-1)

theorem genericLissePieces_of_models (E : EtaleData) (models : GenericLisseModels E) : GenericLissePieces E := by
  intro b c
  obtain ⟨u,h⟩ := models b c
  refine ⟨u,fun k _ _ p n A ψ odd size nt i e S C cx dim comp ↦ ?_⟩
  obtain ⟨U,cu,⟨M⟩,boundary⟩ := h k p n A ψ odd size nt i e S C cx dim comp
  exact ⟨U,cu,⟨M.lissity,fun x hx y hy ↦ M.constantRank ⟨x,hx⟩ ⟨y,hy⟩⟩,boundary⟩

/-- The entire quantitative lisse and rank-constant covering clause
from generic lissity on individual geometric components. -/
theorem uniformStrata_of_generic (E : EtaleData) (generic : GenericLissePieces E) :
    ∀ b : ℕ, ∃ B, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n) (ψ : AddChar k ℂ),
    ringChar k ≠ 2 → A.bounded b → ψ ≠ 1 → ∀ i,
    ∃ L : List (Set (Vec (Alg k) p)), L.length ≤ B ∧ (∀ x, ∃ W ∈ L, x ∈ W) ∧
      ∀ W ∈ L, complexity W B ∧ E.lisse A ψ i W ∧ ∀ x ∈ W, ∀ y ∈ W, E.rank A ψ x i = E.rank A ψ y i := by
  intro b
  choose budget dense using generic b
  let w (p : Fin (b+1)) := (quantitative_cover p.val (p.val+1) (p.val+1) budget).choose
  refine ⟨Finset.univ.sup w, ?_⟩
  intro k _ _ p n A ψ odd size nt i
  let ix : Fin (b+1) := ⟨p, by have := size.1.1; omega⟩
  let P := fun S ↦ E.lisse A ψ i S ∧ ∀ x ∈ S, ∀ y ∈ S, E.rank A ψ x i = E.rank A ψ y i
  have dense' (c e : ℕ) (S : Set (Vec (Alg k) p)) (cx : complexity S c) (dim : affineDim S = ↑e) :=
    fun C h ↦ dense c k p n A ψ odd size nt i e S C cx dim h
  let U : Chart (Alg k) p := ⟨[], []⟩
  have cx : complexity (Set.univ : Set (Vec (Alg k) p)) (p+1) := by
    have eq : U.carrier = Set.univ := by ext; simp [U,Chart.carrier]
    simpa only [eq, Nat.add_zero] using Chart.complexity_carrier (show U.bounded 0 by simp [U, Chart.bounded])
  have cap : dimAtMost (Set.univ : Set (Vec (Alg k) p)) ((p+1 : ℕ)-1 : ℤ) := by
    simpa using dimAtMost_of_affineDim_le _ (affineDim_univ (k := Alg k) p).le
  have h : Cover P Set.univ (w ix) := (quantitative_cover p (p+1) (p+1) budget).choose_spec (Alg k) P dense' _ cx cap
  obtain ⟨L, len, cov, parts⟩ := enlarge_cover h (Finset.le_sup (f := w) (Finset.mem_univ ix))
  exact ⟨L,len,fun x ↦ cov x (Set.mem_univ x),parts⟩

end DimensionGrowth.Fourier
