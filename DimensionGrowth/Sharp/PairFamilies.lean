/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.MatchQuadrics
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m : ℕ} {ι : Type} {U : Ultrafilter ι}
  {A : ι → Submodule k (Vec k n)}
variable {g : ι → Vec k n}

variable [Infinite k] {h : Vec k n} {F P Q B D : Poly k n} {S : Submodule k (Vec k n)}


def repeated (F : Poly k n) (h : Vec k n) :=
  ∃ P Q, Presentation F h P Q ∧ scales (flat h) P Q

theorem pickBase (esc : spread U g) (big : 7 ≤ n)
    (all : ∀ᶠ i in U, ∃ X Y, Presentation F (g i) X Y) :
    ∃ (h : Vec k n) (P Q : Poly k n), h ≠ 0 ∧ Presentation F h P Q ∧
      ∀ᶠ i in U, ∃ X Y, Presentation F (g i) X Y ∧
        (scales (flat h) P Q → scales (flat (g i)) X Y) := by
  rcases U.em (fun i ↦ repeated F (g i)) with doubled|distinct
  · obtain ⟨i,ne,X,Y,p,_⟩ := ((esc.nonzero (by omega)).and doubled).exists
    refine ⟨g i,X,Y,ne,p,?_⟩
    filter_upwards [doubled] with j hit
    obtain ⟨B,D,q,s⟩ := hit
    exact ⟨B,D,q,fun _ ↦ s⟩
  obtain ⟨i,ne,diff,X,Y,p⟩ := ((esc.nonzero (by omega)).and (distinct.and all)).exists
  refine ⟨g i,X,Y,ne,p,?_⟩
  filter_upwards [all] with j hit
  obtain ⟨B,D,q⟩ := hit
  exact ⟨B,D,q,fun s ↦ (diff ⟨X,Y,p,s⟩).elim⟩

def based (F : Poly k n) (h : Vec k n) (P Q : Poly k n) (v : Vec k n) (X Y : Poly k n) :=
  Presentation F v X Y ∧ aligned (flat h ⊓ flat v) P Q X Y ∧
    (scales (flat h) P Q → scales (flat v) X Y)

theorem withBase (esc : spread U g) (big : 7 ≤ n)
    (all : ∀ᶠ i in U, ∃ X Y, Presentation F (g i) X Y) :
    ∃ (h : Vec k n) (P Q : Poly k n) (X Y : ι → Poly k n), h ≠ 0 ∧ Presentation F h P Q ∧
      ∀ᶠ i in U, based F h P Q (g i) (X i) (Y i) := by
  obtain ⟨r,V,W,ne,base,others⟩ := pickBase esc big all
  have ready : ∀ᶠ i in U, ∃ X Y, based F r V W (g i) X Y := by
    filter_upwards [others,base.overlap big ne esc] with i hi ok
    obtain ⟨A,Z,q,cond⟩ := hi
    obtain ⟨X,Y,rep,ag,hyp⟩ := chooseAligned base q ok.1 ok.2
    exact ⟨X,Y,rep,ag,hyp ∘ cond⟩
  let T (i) := if e : ∃ X Y, based F r V W (g i) X Y then
    (e.choose,e.choose_spec.choose) else (0,0)
  refine ⟨r,V,W,fun i ↦ (T i).1,fun i ↦ (T i).2,ne,base,?_⟩
  filter_upwards [ready] with i hi
  have eq : T i = (hi.choose,hi.choose_spec.choose) := dite_eq_left hi
  rw [eq]
  exact hi.choose_spec.choose_spec

theorem tripleTest (esc : spread U g) (big : 7 ≤ n) (ne : h ≠ 0)
    (base : Presentation F h P Q) :
    ∀ᶠ i in U, ∀ᶠ j in U,
      let T := (flat h ⊓ flat (g i)) ⊓ flat (g j)
      visible T P ∧ (¬scales T P Q ∨ scales (flat h) P Q) := by
  have size := flatLarge big ne
  have vis := base.overlap big ne esc
  have ready : ∀ᶠ i in U, ¬scales (flat h ⊓ flat (g i)) P Q ∨ scales (flat h) P Q := by
    by_cases rep : scales (flat h) P Q
    · exact Eventually.of_forall fun _ ↦ Or.inr rep
    exact (keepDistinct esc ((by decide : 3 ≤ 6).trans size) base.right.visible rep).mono fun _ e ↦ Or.inl e
  filter_upwards [esc.nonzero (by omega),vis,ready] with i ni hp cases
  have room : 3 ≤ finrank k (flat h ⊓ flat (g i) : Submodule k _) := by
    have enough := size.trans (rankCut (flat h) ni)
    exact Nat.le_of_succ_le_succ ((by decide : 4 ≤ 6).trans enough)
  have vp := keepVisible esc ((by decide : 2 ≤ 3).trans room) hp.1.visible
  rcases cases with miss|rep
  · filter_upwards [vp,keepDistinct esc room hp.2 miss] with j v nsc
    exact ⟨v,Or.inl nsc⟩
  filter_upwards [vp] with j v
  exact ⟨v,Or.inr rep⟩

theorem patchTogether {l r : Vec k n} {X Y : Poly k n}
    (first : based F h P Q l B D) (second : based F h P Q r X Y)
    (one : primeOn (flat l ⊓ flat r) B) (two : visible (flat l ⊓ flat r) D)
    (pos : visible ((flat h ⊓ flat l) ⊓ flat r) P)
    (cases : ¬scales ((flat h ⊓ flat l) ⊓ flat r) P Q ∨ scales (flat h) P Q) :
    aligned (flat l ⊓ flat r) B D X Y := by
  let T := (flat h ⊓ flat l) ⊓ flat r
  have sub : T ≤ flat l ⊓ flat r := fun _ hx ↦ ⟨hx.1.2,hx.2⟩
  have eq : aligned T B D X Y := by
    intro x hx
    have a := first.2.1 x hx.1
    have b := second.2.1 x ⟨hx.1.1,hx.2⟩
    exact ⟨a.1.symm.trans b.1,a.2.symm.trans b.2⟩
  apply compatiblePair sub eq _ _ (matching first.1 second.1 one two)
  · obtain ⟨x,hx,nz⟩ := pos
    exact ⟨x,hx,by rwa [←(first.2.1 x hx.1).1]⟩
  rcases cases with no|yes
  · left
    rintro ⟨c,e⟩
    exact no ⟨c,fun x hx ↦ by rw [(first.2.1 x hx.1).1,(first.2.1 x hx.1).2,e x hx]⟩
  obtain ⟨c,e⟩ := first.2.2 yes
  exact Or.inr ⟨c,fun x hx ↦ e x hx.1⟩


end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.quarticPairFactors : Prop :=
  ∀ {k : Type} [Field k] [Infinite k] {n : ℕ} {ι : Type} {U : Ultrafilter ι}
    {g : ι → Vec k n} {F : Poly k n}, 7 ≤ n → spread U g →
    (∀ᶠ i in U, ∃ X Y, Presentation F (g i) X Y) →
    ∃ X Y, (∀ᶠ i in U, Presentation F (g i) (X i) (Y i)) ∧ compatible U g X ∧ compatible U g Y

theorem Result.quarticPairFactors : Claim.quarticPairFactors := by
  intro k _ _ n ι U g F big esc all
  obtain ⟨h,P,Q,X,Y,ne,base,good⟩ := withBase esc big all
  have pair : ∀ᶠ i in U, ∀ᶠ j in U, aligned (flat (g i) ⊓ flat (g j)) (X i) (Y i) (X j) (Y j) := by
    filter_upwards [esc.nonzero (by omega),good,tripleTest esc big ne base] with i ni p ready
    filter_upwards [good,ready,p.1.overlap big ni esc] with j q test overlap
    exact patchTogether p q overlap.1 overlap.2 test.1 test.2
  exact ⟨X,Y,good.mono (fun _ e ↦ e.1),
    pair.mono fun _ pi ↦ pi.mono fun _ a x hx hy ↦ (a x ⟨hx,hy⟩).1,
    pair.mono fun _ pi ↦ pi.mono fun _ a x hx hy ↦ (a x ⟨hx,hy⟩).2⟩

end DimensionGrowth
