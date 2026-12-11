/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicLevel
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalVeronesePlane
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! A binary quotient of the three active radical polars gives three
original frequency coordinates. The binary quotient may contain the
original endpoint coordinate y. -/
@[expose] public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth
open RegularRadical

structure QuadricConicFrame {k : Type} [Field k] {N : ℕ} (M : Mat k N) (B : Fin N → Poly k 3) where
  coordinates : Vec k 3 ≃ₗ[k] Vec k 3
  axes : Fin 3 → M.mulVecLin.ker
  output : ∀ t i,eval t (quadricRadicalOutputMap M B (axes i))=veronese (Fin.tail (coordinates t)) i

theorem nineRankThree_conicFrame {k : Type} [Field k] (M : Mat k 6) (rank : M.rank=3)
    (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (essential : quadricZeroCentreTangentEssential M B)
    (E : Vec k 3 ≃ₗ[k] Vec k 3) (axis : ∀ (a : M.mulVecLin.ker) (t : Vec k 3),
      eval t (quadricRadicalOutputMap M B a)=eval (E.symm (flagTailLift (Fin.tail (E t)))) (quadricRadicalOutputMap M B a)) :
    ∃ V : QuadricConicFrame M B,V.coordinates=E := by
  let L := (linearPullback (E.symm.toLinearMap.comp flagTailLift)).toLinearMap.comp (quadricRadicalOutputMap M B)
  have inject : Function.Injective L := LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr (fun a ha ↦ by
    apply Subtype.ext
    apply essential a.val a.property
    intro t
    change a.val ⬝ᵥ quadricZeroCentreOutputs B t=0
    rw [←quadricRadicalOutput_eval,axis]
    change eval ((E.symm.toLinearMap.comp flagTailLift) (Fin.tail (E t))) (quadricRadicalOutputMap M B a)=0
    rw [←eval_linearPullback,show linearPullback _ (quadricRadicalOutputMap M B a)=L a from rfl,ha,map_zero])
  let H := homogeneousSubmodule (Fin 2) k 2
  have sub : L.range≤H := by
    rintro _ ⟨a,rfl⟩
    apply homogeneous_linearPullback
    exact quadricRadicalOutput_homogeneous M B bh _ ⟨a,rfl⟩
  have sur : L.range=H := Submodule.eq_of_le_of_finrank_eq sub (by
    have dim := M.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,rank,Module.finrank_fin_fun] at dim
    rw [LinearMap.finrank_range_of_inj inject,show finrank k H=3 from by rw [show H=_ from rfl,TauCeti.finrank_homogeneousSubmodule_fin_two]]
    omega)
  let q : Fin 3 → Poly k 2 := ![X 0^2,X 0*X 1,X 1^2]
  have mem (i) : q i∈L.range := by
    rw [sur]
    fin_cases i
    · exact isHomogeneous_X_pow ..
    · exact (isHomogeneous_X k (0:Fin 2)).mul (isHomogeneous_X k 1)
    · exact isHomogeneous_X_pow ..
  choose a h using mem
  refine ⟨⟨E,a,?_⟩,rfl⟩
  intro t i
  have v := congrArg (eval (Fin.tail (E t))) (h i)
  change eval _ (linearPullback (E.symm.toLinearMap.comp flagTailLift) _)=_ at v
  rw [eval_linearPullback] at v
  rw [axis]
  exact v.trans (by fin_cases i <;> simp [q,veronese])

namespace QuadricConicFrame
variable {k : Type} [Field k] {N : ℕ} {M : Mat k N} {B : Fin N → Poly k 3}

def frequency (V : QuadricConicFrame M B) (v : Vec k N) : Vec k 3 := fun i ↦ (V.axes i).val ⬝ᵥ v

def mixed (w : Vec k 3) (p : Vec k 2) : k := w 0*p 1^2+w 2*p 0^2-2*w 1*(p 0*p 1)

theorem sweepEquation [NeZero (2:k)] (V : QuadricConicFrame M B) (sym : M.IsSymm)
    (bh : ∀ i,(B i).IsHomogeneous 2) (d v : Vec k N) (p t : Vec k 3) (b r : k) (den : b+r≠0)
    (hit : quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range) :
    disc (V.frequency v)+b*r/(b+r)*mixed (V.frequency v) (Fin.tail (V.coordinates p))=0 := by
  let w := V.frequency v
  let U := b*r/(b+r)
  let s := b+r
  let x := Fin.tail (V.coordinates (t+(r/(b+r)) • p))
  let y := Fin.tail (V.coordinates p)
  have coeff (i : Fin 3) : w i+s*veronese x i+U*veronese y i=0 := by
    have c := quadricRegularRadical_compatibility M sym B bh d v p t b r den hit (V.axes i)
    simpa only [w,frequency,s,x,U,y,V.output] using c
  have c0 := coeff 0
  have c1 := coeff 1
  have c2 := coeff 2
  change w 0+s*x 0^2+U*y 0^2=0 at c0
  change w 1+s*(x 0*x 1)+U*(y 0*y 1)=0 at c1
  change w 2+s*x 1^2+U*y 1^2=0 at c2
  change w 0*w 2-w 1^2+U*(w 0*y 1^2+w 2*y 0^2-2*w 1*(y 0*y 1))=0
  linear_combination (w 2+U*y 1^2)*c0 + (-w 1-U*(y 0*y 1)+s*(x 0*x 1))*c1 - s*x 0^2*c2

theorem levelCard [Fintype k] (V : QuadricConicFrame M B) (w : Vec k 3) :
    {x : Vec k 3 | ∀ Q∈(quadricRadicalOutputMap M B).range,eval x Q=eval w Q}.ncard≤4*Fintype.card k := by
  let E := V.coordinates
  let t := Fin.tail (E w)
  let Y := ({![t 0,t 1],![t 0,-t 1],![-t 0,t 1],![-t 0,-t 1]} : Finset (Vec k 2))
  have cap : Y.card≤4 := (card_insert_le ..).trans (Nat.add_le_add_right ((card_insert_le ..).trans
    (Nat.add_le_add_right (card_le_two ..) 1)) 1)
  let f (x : Vec k 3) := (Fin.tail (E x),E x 0)
  have inj : Function.Injective f := by
    intro x y eq
    apply E.injective
    have h := congrArg (fun z : Vec k 2 × k ↦ Fin.cons (α:=fun _ ↦ k) z.2 z.1) eq
    simpa only [f,Fin.cons_self_tail] using h
  let Z := {x : Vec k 3 | ∀ Q∈(quadricRadicalOutputMap M B).range,eval x Q=eval w Q}
  have maps : Set.MapsTo f Z ((Y : Set (Vec k 2)) ×ˢ (Set.univ : Set k)) := by
    intro x hx
    let z := Fin.tail (E x)
    have fixed (i : Fin 3) : veronese z i=veronese t i := (V.output x i).symm.trans
      ((hx _ ⟨V.axes i,rfl⟩).trans (V.output w i))
    have a : z 0^2=t 0^2 := fixed 0
    have b : z 1^2=t 1^2 := fixed 2
    refine ⟨?_,Set.mem_univ _⟩
    change z∈Y
    have rep : z=![z 0,z 1] := by ext i;fin_cases i <;> rfl
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp a with h|h <;> rcases sq_eq_sq_iff_eq_or_eq_neg.mp b with l|l <;>
      rw [rep,h,l] <;> simp [Y]
  have bd := Set.ncard_le_ncard_of_injOn _ maps inj.injOn (Set.toFinite _)
  rw [Set.ncard_prod,Set.ncard_coe_finset,Set.ncard_univ,Nat.card_eq_fintype_card] at bd
  exact bd.trans (Nat.mul_le_mul_right _ cap)

end QuadricConicFrame
end DimensionGrowth
