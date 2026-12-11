/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.QuadricSystems.SingleLineQuadricRulingFrame
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.SegreHermitianHighSupport
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SevenOutputs.SevenOutputNonzeroCentreComplexity
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! The ordinary two-condition quadric ruling base has uniform complexity.
Its endpoint fibre has dimension at most three, and the top-component
directions are computed without any choices of ruling coordinates. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineOrdinaryRuling
variable {k : Type} [Field k] {M : NormalForms k 4 4}

private def rulingPairs (M : NormalForms k 4 4) (e : Vec k 4) : Set (Vec k (4+4)) :=
  {z | ∃ a b : k,back (m:=4) z=a • M.mapValue (front (n:=4) z)+b • e}

private theorem rulingPairs_size : ∃ b,∀ (k : Type) [Field k] [IsAlgClosed k] (M : NormalForms k 4 4) (e : Vec k 4),
    complexity (rulingPairs M e) b ∧ dimAtMost (rulingPairs M e) 6 := by
  obtain ⟨b,image⟩ := parametrizedImage_complexity 4 2 8 5 3
  refine ⟨b,?_⟩
  intro k _ _ M e
  let P (j : Fin 4) : Poly k (4+2) := X (j.castAdd 2)
  let Q (j : Fin 4) : Poly k (4+2) := X ((0:Fin 2).natAdd 4)*rename (Fin.castAdd 2) (M.outputs j)+X ((1:Fin 2).natAdd 4)*C (e j)
  let F := Fin.append P Q
  let U := (Set.univ : Set (Vec k 4))
  have cu : complexity U 5 := by
    let C : DimensionGrowth.Chart k 4 := ⟨[],[]⟩
    simpa [U,C,DimensionGrowth.Chart.carrier] using (DimensionGrowth.Chart.complexity_carrier (U:=C) (b:=0) (by simp [C,DimensionGrowth.Chart.bounded]))
  have val (p : Vec k 4) (y : Vec k 2) : (fun i ↦ eval (Fin.append p y) (F i))=Fin.append p (y 0 • M.mapValue p+y 1 • e) := by
    funext i
    cases i using Fin.addCases with
    | left j => simp [F,P]
    | right j =>
      rw [show F (j.natAdd 4)=Q j from Fin.append_right ..,Fin.append_right]
      simp only [Q,map_add,map_mul,eval_X,Fin.append_right,eval_rename,eval_C,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      rw [show Fin.append p y ∘ Fin.castAdd 2=p from funext (Fin.append_left p y)]
      rfl
  have eq : rulingPairs M e=parametrizedImage U F := by
    ext z
    constructor
    · rintro ⟨a,b,h⟩
      refine ⟨front (n:=4) z,Set.mem_univ _,![a,b],?_⟩
      rw [val,show (![a,b] : Vec k 2) 0=a from rfl,show (![a,b] : Vec k 2) 1=b from rfl,←h]
      exact Fin.append_castAdd_natAdd
    · rintro ⟨p,_,y,h⟩
      rw [val] at h
      subst z
      refine ⟨y 0,y 1,?_⟩
      rw [show front (n:=4) (Fin.append p (y 0 • M.mapValue p+y 1 • e))=p from funext (Fin.append_left p _)]
      exact funext (Fin.append_right p _)
  rw [eq]
  refine ⟨image k U F cu ?_,dimAtMost_of_affineDim_le _ ((parametrizedImage_dimension U F).trans_eq (by rw [affineDim_univ];rfl))⟩
  intro i
  change Fin (4+4) at i
  cases i using Fin.addCases with
  | left j => simp [F,P]
  | right j =>
    rw [show F (j.natAdd 4)=Q j from Fin.append_right ..]
    apply (totalDegree_add ..).trans (max_le ?_ ?_)
    · exact (totalDegree_mul ..).trans (Nat.add_le_add ((totalDegree_X _).le)
        ((totalDegree_rename_le ..).trans (M.quadratic j).totalDegree_le))
    · exact (totalDegree_mul ..).trans (by simp)

namespace SquareProjection
variable (B : SquareProjection M)

def ordinaryBase : Set (Vec k (4+4)) :=
  {z | (∃ a : k,B.R (back (m:=4) z)=a • B.R (M.mapValue (front (n:=4) z))) ∧
    back (m:=4) z∉k ∙ M.mapValue (front (n:=4) z)}

/-- Two base conditions in the original eight displacement and frequency parameters. -/
theorem ordinaryBase_size : ∃ b,∀ (k : Type) [Field k] [IsAlgClosed k] (M : NormalForms k 4 4) (B : SquareProjection M),
    complexity B.ordinaryBase b ∧ codimAtLeast B.ordinaryBase 2 := by
  obtain ⟨d,size⟩ := rulingPairs_size
  obtain ⟨a,comp⟩ := constructibleComplement_bound 8 d
  refine ⟨d+a+d*a,?_⟩
  intro k _ _ M B
  have dim := B.R.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr B.ontoR,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  obtain ⟨e,_,all⟩ := finrank_eq_one_iff'.mp (show finrank k B.R.ker=1 by omega)
  have normal (z : Vec k 8) : (∃ a : k,B.R (back (m:=4) z)=a • B.R (M.mapValue (front (n:=4) z))) ↔ z∈rulingPairs M e.val := by
    constructor
    · rintro ⟨a,eq⟩
      let y : B.R.ker := ⟨back (m:=4) z-a • M.mapValue (front (n:=4) z),by simp [LinearMap.mem_ker,eq]⟩
      obtain ⟨b,h⟩ := all y
      refine ⟨a,b,?_⟩
      have hb : b • e.val=back (m:=4) z-a • M.mapValue (front (n:=4) z) := congrArg Subtype.val h
      rw [hb];abel
    · rintro ⟨a,b,h⟩
      exact ⟨a,by rw [h,map_add,map_smul,map_smul,show B.R e.val=0 from e.property,smul_zero,add_zero]⟩
  have eq : B.ordinaryBase=rulingPairs M e.val ∩ (rulingPairs M 0)ᶜ := by
    ext z
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [←normal]
    apply and_congr_right
    intro _
    apply not_congr
    simp only [Submodule.mem_span_singleton,rulingPairs,Set.mem_ofPred_eq,smul_zero,add_zero,exists_const]
    exact exists_congr fun _ ↦ eq_comm
  rw [eq]
  refine ⟨(size k M e.val).1.inter (comp k _ (size k M 0).1),Or.inr ⟨by decide,?_⟩⟩
  exact affineDim_le_of_dimAtMost (dimAtMost_subset Set.inter_subset_left (size k M e.val).2)

private theorem displacement_nonzero {p v : Vec k 4} {μ : k} (freq : B.R v=μ • B.R (M.mapValue p))
    {z : Vec k (4+2)} (hz : z∈twoEndpointFiber M p v) : B.P p≠0 := by
  intro h
  have hp := B.base p h
  have eq := congrArg B.R hz.2.2.2
  simp only [map_add,map_smul,map_neg,freq,hp,map_zero,smul_zero,neg_zero,B.read,h,add_zero,←add_smul] at eq
  have nz : back (m:=4) z 0+back (m:=4) z 1≠0 := right_ne_zero_of_mul hz.1
  have n := (smul_eq_zero.mp eq).resolve_left nz
  exact hz.2.1 (B.base _ (binarySquare_eq_zero.mp n))

private theorem endpoint_dimension [IsAlgClosed k] (c : Chart M) {μ η : k} (ne : η≠0)
    (onRuling : ∀ z∈twoEndpointFiber M c.displacement (c.J ![μ,η]),front (n:=2) z∈c.A.range) :
    dimAtMost (twoEndpointFiber M c.displacement (c.J ![μ,η])) 3 := by
  let S := twoEndpointFiber M c.displacement (c.J ![μ,η])
  obtain ⟨b,family⟩ := twoEndpointFamily_complexity 4 4
  let y := Fin.append c.displacement (c.J ![μ,η])
  have sheet : {z : Vec k (4+2) | Fin.append y z∈twoEndpointFamily M}=S := by
    ext z
    change back (Fin.append y z)∈twoEndpointFiber M (front (front (Fin.append y z))) (back (front (Fin.append y z))) ↔ _
    rw [show front (Fin.append y z)=y from funext (Fin.append_left y z),
      show back (Fin.append y z)=z from funext (Fin.append_right y z),
      show front (n:=4) y=c.displacement from funext (Fin.append_left _ _),
      show back (m:=4) y=c.J ![μ,η] from funext (Fin.append_right _ _)]
  have size : complexity S b := sheet ▸ (family k M).fibre y
  have dim : dimAtMost (c.A.range : Set (Vec k 4)) 3 := dimAtMost_of_affineDim_le (c.A.range : Set (Vec k 4)) (by
    rw [subspace_affineDim,LinearMap.finrank_range_of_inj c.normal_injective,finrank_fin_fun])
  apply incidence_dimension_over_head (a:=3) (d:=0) S size _ dim onRuling
  intro t
  apply dimAtMost_zero_of_finite
  apply Set.Subsingleton.finite
  intro x hx y hy
  obtain ⟨s,_,_,_,hs⟩ := c.endpoint_parameters ne hx (onRuling _ hx)
  obtain ⟨u,_,_,_,hu⟩ := c.endpoint_parameters ne hy (onRuling _ hy)
  have frontEq (w) (q : Vec k 3) (h : Fin.append t w=c.parameters μ η q) : t=c.A q := by
    exact funext fun i ↦ (Fin.append_left t w i).symm.trans ((congrFun h (i.castAdd 2)).trans (Fin.append_left _ _ i))
  have eq := c.normal_injective ((frontEq x s hs).symm.trans (frontEq y u hu))
  subst u
  exact funext fun i ↦ (Fin.append_right t x i).symm.trans ((congrFun (hs.trans hu.symm) (i.natAdd 4)).trans (Fin.append_right t y i))

/-- Every independent ordinary quadric ruling has dimension at most three.
At dimension three every top component of any retained endpoint subset
gives four affine directions in the actual eight twist parameters. -/
theorem ordinaryGeometry [IsAlgClosed k] [NeZero (2:k)] (three : (3:k)≠0) (y : Vec k (4+4)) (hy : y∈B.ordinaryBase)
    (S : Set (Vec k (4+2))) (keep : S⊆twoEndpointFiber M (front (n:=4) y) (back (m:=4) y)) :
    dimAtMost S 3 ∧ ∀ C,topComponent S C 3 → 4≤finrank k (outputDirections (segreEndpointCoefficients M (front (n:=4) y)) C) := by
  obtain ⟨⟨μ,freq⟩,ind⟩ := hy
  rcases S.eq_empty_or_nonempty with empty|⟨z,hz⟩
  · refine ⟨Or.inl empty,?_⟩
    intro C top
    have ec : C=∅ := Set.subset_empty_iff.mp (by simpa [empty,vanishingIdeal_empty] using top.2.2.2)
    have g := top.2.2.1
    rw [ec,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton] at g
    exact (WithBot.bot_ne_coe g).elim
  obtain ⟨c,hp,hv,all⟩ := B.endpoint_chart (B.displacement_nonzero freq (keep hz)) freq ind ⟨z,keep hz⟩
  rw [←hp,←hv] at all keep
  refine ⟨dimAtMost_subset keep (endpoint_dimension c one_ne_zero all),?_⟩
  intro C top
  rw [←hp]
  exact c.topComponent_fourDirections (NeZero.ne _) three one_ne_zero S C keep (fun w hw ↦ all _ (keep hw)) top

end SquareProjection
end DimensionGrowth.SingleLineOrdinaryRuling
