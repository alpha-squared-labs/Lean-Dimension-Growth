/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.FivePairs
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m : ℕ} {ι : Type} {U : Ultrafilter ι}
  {A : ι → Submodule k (Vec k n)}
variable {g : ι → Vec k n}

variable [Infinite k] {h : Vec k n} {F P Q B D : Poly k n} {S : Submodule k (Vec k n)}


def fiveBased (F : Poly k n) (h : Vec k n) (P Q : Poly k n) (v : Vec k n) (X Y : Poly k n) :=
  FivePresentation F v X Y ∧ aligned (flat h ⊓ flat v) P Q X Y

theorem fiveWithBase (esc : spread U g) (big : 7 ≤ n)
    (all : ∀ᶠ i in U, ∃ X Y, FivePresentation F (g i) X Y) :
    ∃ (h : Vec k n) (P Q : Poly k n) (X Y : ι → Poly k n), h ≠ 0 ∧ FivePresentation F h P Q ∧
      ∀ᶠ i in U, fiveBased F h P Q (g i) (X i) (Y i) := by
  obtain ⟨o,no,V,W,base⟩ := ((esc.nonzero (by omega)).and all).exists
  let r := g o
  have ready : ∀ᶠ i in U, ∃ X Y, fiveBased F r V W (g i) X Y := by
    filter_upwards [all,base.overlap big no esc] with i hi ok
    obtain ⟨A,Z,q⟩ := hi
    obtain ⟨X,Y,rep,ag,_⟩ := fiveAdjust q (fiveMatching base q ok.1 ok.2)
    exact ⟨X,Y,rep,ag⟩
  let T (i) := if e : ∃ X Y, fiveBased F r V W (g i) X Y then
    (e.choose,e.choose_spec.choose) else (0,0)
  refine ⟨r,V,W,fun i ↦ (T i).1,fun i ↦ (T i).2,no,base,?_⟩
  filter_upwards [ready] with i hi
  have eq : T i = (hi.choose,hi.choose_spec.choose) := dite_eq_left hi
  rw [eq]
  exact hi.choose_spec.choose_spec

theorem fivePatch {l r : Vec k n} {X Y : Poly k n}
    (first : fiveBased F h P Q l B D) (second : fiveBased F h P Q r X Y)
    (one : primeOn (flat l ⊓ flat r) B) (two : visible (flat l ⊓ flat r) D)
    (pos : visible ((flat h ⊓ flat l) ⊓ flat r) P) :
    aligned (flat l ⊓ flat r) B D X Y := by
  let T := (flat h ⊓ flat l) ⊓ flat r
  have sub : T ≤ flat l ⊓ flat r := fun _ hx ↦ ⟨hx.1.2,hx.2⟩
  have eq : aligned T B D X Y := by
    intro x hx
    have a := first.2 x hx.1
    have b := second.2 x ⟨hx.1.1,hx.2⟩
    exact ⟨a.1.symm.trans b.1,a.2.symm.trans b.2⟩
  apply directAgreement sub eq _ (fiveMatching first.1 second.1 one two)
  · obtain ⟨x,hx,nz⟩ := pos
    exact ⟨x,hx,by rwa [←(first.2 x hx.1).1]⟩
end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.quinticPairFactors : Prop :=
  ∀ {k : Type} [Field k] [Infinite k] {n : ℕ} {ι : Type} {U : Ultrafilter ι}
    {g : ι → Vec k n} {F : Poly k n}, 7 ≤ n → spread U g →
    (∀ᶠ i in U, ∃ X Y, FivePresentation F (g i) X Y) →
    ∃ X Y, (∀ᶠ i in U, FivePresentation F (g i) (X i) (Y i)) ∧ compatible U g X ∧ compatible U g Y

theorem Result.quinticPairFactors : Claim.quinticPairFactors := by
  intro k _ _ n ι U g F big esc all
  obtain ⟨h,P,Q,X,Y,ne,base,good⟩ := fiveWithBase esc big all
  have pair : ∀ᶠ i in U, ∀ᶠ j in U, aligned (flat (g i) ⊓ flat (g j)) (X i) (Y i) (X j) (Y j) := by
    filter_upwards [esc.nonzero (by omega),good,base.overlap big ne esc] with i ni p cut
    have room : 2 ≤ finrank k (flat h ⊓ flat (g i) : Submodule k _) :=
      Nat.le_of_succ_le_succ ((by decide : 3 ≤ 6).trans ((flatLarge big ne).trans (rankCut (flat h) ni)))
    filter_upwards [good,keepVisible esc room cut.1.visible,p.1.overlap big ni esc] with j q test overlap
    exact fivePatch p q overlap.1 overlap.2 test
  exact ⟨X,Y,good.mono (fun _ e ↦ e.1),
    pair.mono fun _ pi ↦ pi.mono fun _ a x hx hy ↦ (a x ⟨hx,hy⟩).1,
    pair.mono fun _ pi ↦ pi.mono fun _ a x hx hy ↦ (a x ⟨hx,hy⟩).2⟩



def Claim.quinticHyperplaneTest : Prop :=
  ∀ {k : Type} [Field k] [Infinite k] {n : ℕ} {ι : Type} {U : Ultrafilter ι}
    {g : ι → Vec k (n+1)} {F : Poly k (n+1)},
    8 ≤ n+1 → F.IsHomogeneous 5 → Irreducible F → spread U g →
      ∀ᶠ i in U, integralAt F (g i)

theorem Result.quinticHyperplaneTest : Claim.quinticHyperplaneTest := by
  intro k _ _ n ι U g F size hom irr esc
  apply (U.em _).resolve_right
  intro bad
  have all : ∀ᶠ i in U, ∃ X Y, FivePresentation F (g i) X Y := by
    filter_upwards [bad,esc.nonzero (by omega),noDivisor irr (by rw [hom.totalDegree irr.ne_zero];decide) (by rw [hom.totalDegree irr.ne_zero];omega) esc] with i split ne out
    exact presentFive hom irr ne out split
  obtain ⟨X,Y,good,fst,snd⟩ := quinticPairFactors (by omega) esc all
  obtain ⟨P,dp,px⟩ := sharpPatchPlanes (by omega) esc 3 X
    (good.mono (fun _ h ↦ h.fst.totalDegree_le)) fst
  obtain ⟨Q,dq,qy⟩ := sharpPatchPlanes (by omega) esc 2 Y
    (good.mono (fun _ h ↦ h.snd.totalDegree_le)) snd
  have eq : F=P*Q := by
    apply sub_eq_zero.mp
    apply dense esc (by omega)
    filter_upwards [good,px,qy] with i pres pi qi
    intro x hx
    rw [map_sub,map_mul,pi x hx,qi x hx,pres.factor x hx,sub_self]
  have nonzero : P*Q ≠ 0 := eq ▸ irr.ne_zero
  have deg := hom.totalDegree irr.ne_zero
  rw [eq,totalDegree_mul_of_isDomain (left_ne_zero_of_mul nonzero) (right_ne_zero_of_mul nonzero)] at deg
  rcases irr.isUnit_or_isUnit eq with p|q
  · have := unitDegree p
    omega
  · have := unitDegree q
    omega

end DimensionGrowth
