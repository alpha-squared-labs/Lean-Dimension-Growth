/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.Estimates.SixOutputMovingRankOne
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.NonzeroCentreLevels
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineDifferential
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents

/-! When the forgotten mixed tensor is decomposable, the first two
coordinates are recovered up to simultaneous sign. Every nonzero fibre
off one binary direction then consists of at most two opposite points. -/
public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth
namespace SixOutputMovingLevels
variable {k : Type} [Field k]

private def head (p : Vec k 4) : Vec k 2 := ![p 0,p 1]
private def tail (p : Vec k 4) : Vec k 2 := ![p 2,p 3]

private theorem expand (p : Vec k 4) :
    baseLineQuadraticValue p=baseLineQuadraticValue (baseLineTransverse k (head p))+
      baseLineTensor (head p) (tail p) := by
  funext i
  fin_cases i <;> simp [head,tail,baseLineQuadraticValue,baseLineTensor,baseLineTransverse,baseLineMixedMap]

private theorem tensor_injective (A : Vec k 7 →ₗ[k] Vec k 6) (u z v : Vec k 2)
    (ker : A.ker=k ∙ baseLineTensor u z) (off : v∉k ∙ u) :
    Function.Injective (A.comp (baseLineMixedMap (baseLineTransverse k v))) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  have inside : baseLineTensor v w∈A.ker := hw
  obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp (ker ▸ inside)
  by_contra nw
  obtain ⟨j,hit⟩ := Function.ne_iff.mp nw
  have hj : w j≠0 := hit
  apply off
  refine Submodule.mem_span_singleton.mpr ⟨a*z j/w j,funext fun i ↦ ?_⟩
  have coord := congrFun eq (baseLineMixedIndex i j)
  change a*baseLineTensor u z _=baseLineTensor v w _ at coord
  rw [baseLineTensor_entry,baseLineTensor_entry] at coord
  change a*z j/w j*u i=v i
  field_simp
  linear_combination coord

private theorem binarySigns {a b c d : k} (aa : c^2=a^2) (ab : c*d=a*b) (bb : d^2=b^2) :
    (c=a ∧ d=b) ∨ (c= -a ∧ d= -b) := by
  by_cases az : a=0
  · have cz : c=0 := (sq_eq_zero_iff.mp (by simpa [az] using aa))
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp bb with h | h
    · exact Or.inl ⟨cz.trans az.symm,h⟩
    · exact Or.inr ⟨by simp [az,cz],h⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp aa with h | h
  · exact Or.inl ⟨h,mul_left_cancel₀ az (h ▸ ab)⟩
  · refine Or.inr ⟨h,mul_left_cancel₀ az ?_⟩
    rw [h] at ab
    linear_combination -ab

private theorem recover_head (A : Vec k 7 →ₗ[k] Vec k 6) (u z : Vec k 2)
    (ker : A.ker=k ∙ baseLineTensor u z) (p t : Vec k 4)
    (level : A (baseLineQuadraticValue t)=A (baseLineQuadraticValue p)) : head t=head p ∨ head t= -head p := by
  have diff : baseLineQuadraticValue t-baseLineQuadraticValue p∈A.ker := by
    change A (_-_)=0
    rw [map_sub,level,sub_self]
  obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp (ker ▸ diff)
  have pure (j : Fin 7) (hj : baseLineTensor u z j=0) : baseLineQuadraticValue t j=baseLineQuadraticValue p j := by
    have c := congrFun eq j
    change a*baseLineTensor u z j=baseLineQuadraticValue t j-baseLineQuadraticValue p j at c
    rw [hj,mul_zero] at c
    exact sub_eq_zero.mp c.symm
  rcases binarySigns (a:=p 0) (b:=p 1) (c:=t 0) (d:=t 1) (pure 0 rfl) (pure 1 rfl) (pure 2 rfl) with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl (by funext i;fin_cases i <;> simp [head,a,b])
  · exact Or.inr (by funext i;fin_cases i <;> simp [head,a,b])

private theorem signed_fibre (A : Vec k 7 →ₗ[k] Vec k 6) (u z : Vec k 2)
    (ker : A.ker=k ∙ baseLineTensor u z) (p t : Vec k 4) (off : head p∉k ∙ u)
    (level : A (baseLineQuadraticValue t)=A (baseLineQuadraticValue p)) : t=p ∨ t= -p := by
  have inject (x : Vec k 4) (eqH : head x=head p)
      (eqA : A (baseLineQuadraticValue x)=A (baseLineQuadraticValue p)) : x=p := by
    rw [expand x,expand p,eqH,map_add,map_add] at eqA
    have eqT : tail x=tail p := tensor_injective A u z _ ker off (add_left_cancel eqA)
    funext i;fin_cases i
    · exact congrFun eqH 0
    · exact congrFun eqH 1
    · exact congrFun eqT 0
    · exact congrFun eqT 1
  rcases recover_head A u z ker p t level with plus | minus
  · exact Or.inl (inject t plus level)
  · apply Or.inr
    apply neg_eq_iff_eq_neg.mp
    apply inject
    · have n : head (-t)= -head t := by funext i;fin_cases i <;> rfl
      rw [n,minus,neg_neg]
    · have neg (x : Vec k 4) : baseLineQuadraticValue (-x)=baseLineQuadraticValue x := by
        funext i;fin_cases i <;> simp [baseLineQuadraticValue]
      rw [neg,level]

/-- For a decomposable mixed kernel every nonzero level is contained in
two affine lines parallel to one fixed base direction z. Neither the
field nor the output point needs a choice of square root. -/
theorem parallelFibre (A : Vec k 7 →ₗ[k] Vec k 6) (u z : Vec k 2)
    (ker : A.ker=k ∙ ![0,0,0,u 0*z 0,u 0*z 1,u 1*z 0,u 1*z 1]) (p t : Vec k 4)
    (active : A (baseLineQuadraticValue p)≠0) (level : A (baseLineQuadraticValue t)=A (baseLineQuadraticValue p)) :
    ∃ a : k,t=p+a • baseLineCoordinates k z ∨ t= -p+a • baseLineCoordinates k z := by
  have axis : A.ker=k ∙ baseLineTensor u z := ker
  have hp : head p≠0 := by
    intro h
    rw [(baseLineQuadraticValue_zero p).mpr ⟨congrFun h 0,congrFun h 1⟩,map_zero] at active
    exact active rfl
  have one (x : Vec k 4) (same : head x=head p) (eq : A (baseLineQuadraticValue x)=A (baseLineQuadraticValue p)) :
      ∃ a : k,x=p+a • baseLineCoordinates k z := by
    rw [expand x,expand p,same,map_add,map_add] at eq
    have both := add_left_cancel eq
    let D := baseLineMixedMap (baseLineTransverse k (head p))
    have member : D (tail x-tail p)∈A.ker := by
      change A (D (_-_))=0
      rw [D.map_sub,map_sub,show A (D (tail x))=A (D (tail p)) from both,sub_self]
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (axis ▸ member)
    have ray := baseLineTensor_ray (x:=u) (z:=z) (y:=head p) (w:=tail x-tail p) hp hb
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp ray
    refine ⟨a,funext fun i ↦ ?_⟩
    have hx : x 0=p 0 := congrFun same 0
    have hy : x 1=p 1 := congrFun same 1
    have hz : a*z 0=x 2-p 2 := congrFun ha 0
    have hw : a*z 1=x 3-p 3 := congrFun ha 1
    fin_cases i <;> simp [baseLineCoordinates,hx,hy] <;> first | linear_combination -hz | linear_combination -hw
  rcases recover_head A u z axis p t level with same | neg
  · obtain ⟨a,ha⟩ := one t same level
    exact ⟨a,Or.inl ha⟩
  · have negH : head (-t)=head p := by
      rw [show head (-t)= -head t from funext (fun i ↦ by fin_cases i <;> rfl),neg,neg_neg]
    have negQ : baseLineQuadraticValue (-t)=baseLineQuadraticValue t := by
      funext i;fin_cases i <;> simp [baseLineQuadraticValue]
    obtain ⟨a,ha⟩ := one (-t) negH (negQ ▸ level)
    refine ⟨-a,Or.inr ?_⟩
    simpa only [neg_neg,neg_add,neg_smul] using congrArg Neg.neg ha

/-- Off the exceptional transverse direction the six outputs still
separate points up to simultaneous sign. -/
theorem parallelFibre_sign (A : Vec k 7 →ₗ[k] Vec k 6) (u z : Vec k 2)
    (ker : A.ker=k ∙ ![0,0,0,u 0*z 0,u 0*z 1,u 1*z 0,u 1*z 1]) (p t : Vec k 4)
    (off : (![p 0,p 1] : Vec k 2)∉k ∙ u)
    (level : A (baseLineQuadraticValue t)=A (baseLineQuadraticValue p)) : t=p ∨ t= -p :=
  signed_fibre A u z ker p t off level

/-- Translations along the kernel axis preserve every scaled endpoint
in the exceptional transverse direction, including points on the base. -/
theorem parallelFibre_translate (A : Vec k 7 →ₗ[k] Vec k 6) (u z : Vec k 2)
    (ker : A.ker=k ∙ ![0,0,0,u 0*z 0,u 0*z 1,u 1*z 0,u 1*z 1]) (p : Vec k 4)
    (ray : (![p 0,p 1] : Vec k 2)∈k ∙ u) (s a : k) :
    A (baseLineQuadraticValue (s • p+a • baseLineCoordinates k z))=s^2 • A (baseLineQuadraticValue p) := by
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp ray
  have h₀ : b*u 0=p 0 := congrFun hb 0
  have h₁ : b*u 1=p 1 := congrFun hb 1
  have zero : A (baseLineTensor u z)=0 := (ker.symm ▸ Submodule.mem_span_singleton_self _ :
    baseLineTensor u z∈A.ker)
  have eq : baseLineQuadraticValue (s • p+a • baseLineCoordinates k z)=
      s^2 • baseLineQuadraticValue p+(s*a*b) • baseLineTensor u z := by
    funext i;fin_cases i <;> simp [baseLineQuadraticValue,baseLineCoordinates,baseLineTensor,baseLineMixedMap,
      baseLineTransverse,←h₀,←h₁] <;> ring
  rw [eq,map_add,map_smul,map_smul,zero,smul_zero,add_zero]

/-- On the exceptional direction the entire affine lines occur, including
all their translates along z in the original finite field. -/
theorem parallelFibre_exact (A : Vec k 7 →ₗ[k] Vec k 6) (u z : Vec k 2)
    (ker : A.ker=k ∙ ![0,0,0,u 0*z 0,u 0*z 1,u 1*z 0,u 1*z 1]) (p t : Vec k 4)
    (active : A (baseLineQuadraticValue p)≠0) (ray : (![p 0,p 1] : Vec k 2)∈k ∙ u) :
    A (baseLineQuadraticValue t)=A (baseLineQuadraticValue p) ↔
      ∃ a : k,t=p+a • baseLineCoordinates k z ∨ t= -p+a • baseLineCoordinates k z := by
  refine ⟨parallelFibre A u z ker p t active,?_⟩
  rintro ⟨a,rfl | rfl⟩
  · simpa using parallelFibre_translate A u z ker p ray 1 a
  · simpa using parallelFibre_translate A u z ker p ray (-1) a

/-- In moving coordinates all exceptional output values lie in a space
of dimension at most two. Every nonempty fibre outside this space
consists of at most two points. -/
theorem outputPlane (A : Vec k 7 →ₗ[k] Vec k 6) (u z : Vec k 2) (nz : z≠0)
    (ker : A.ker=k ∙ ![0,0,0,u 0*z 0,u 0*z 1,u 1*z 0,u 1*z 1]) :
    ∃ W : Submodule k (Vec k 6),finrank k W≤2 ∧
      ∀ (p t : Vec k 4),A (baseLineQuadraticValue p)∉W →
        A (baseLineQuadraticValue t)=A (baseLineQuadraticValue p) → t=p ∨ t= -p := by
  have axis : A.ker=k ∙ baseLineTensor u z := ker
  let X := baseLineTransverse k u
  let D := A.comp (baseLineMixedMap X)
  let E := k ∙ A (baseLineQuadraticValue X)
  let W := D.range⊔E
  have killed : z∈D.ker := (axis.symm ▸ Submodule.mem_span_singleton_self (baseLineTensor u z) :
    baseLineTensor u z∈A.ker)
  have rk : 1≤finrank k D.ker := Submodule.one_le_finrank_iff.mpr (fun zero ↦ nz ((Submodule.mem_bot k).mp (zero ▸ killed)))
  have bal := D.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at bal
  have sum := Submodule.finrank_sup_add_finrank_inf_eq D.range E
  have small : finrank k E≤1 := (finrank_span_le_card _).trans (by simp)
  refine ⟨W,by dsimp only [W]; omega,fun p t outside level ↦ signed_fibre A u z axis p t (fun hp ↦ outside ?_) level⟩
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp hp
  rw [expand,map_add,←hb]
  apply W.add_mem
  · apply (show E≤W from le_sup_right)
    apply Submodule.mem_span_singleton.mpr
    refine ⟨b^2,?_⟩
    rw [←A.map_smul]
    apply congrArg A
    funext i;fin_cases i <;> simp [X,baseLineQuadraticValue,baseLineTransverse] <;> ring
  · apply (show D.range≤W from le_sup_left)
    refine ⟨b • tail p,?_⟩
    apply congrArg A
    funext i;fin_cases i <;> simp [X,baseLineMixedMap,baseLineTransverse,baseLineTensor] <;> ring

/-- Both original output parameters of a three-dimensional nonzero-centre
incidence belong to one fixed output subspace of codimension at least four.
This plane applies to the actual geometric presentation of the cubic. -/
theorem movingCentre_outputPlane {k : Type} [Field k] {n : ℕ} (E : Endpoint k n 6 4)
    (li : LinearIndependent (Alg k) E.H) (two : (2:Alg k)≠0)
    (line : singleLine (endpointNormalForms E li).base) (gen : (endpointNormalForms E li).genericallyFinite)
    (small : ∀ y≠0,affineDim ((endpointNormalForms E li).fiber y)≤1)
    (moving : ∃ τ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction n τ (geometricEndpointFreePlane E)≠geometricEndpointFreePlane E) :
    let M := endpointNormalForms E li
    ∃ W : Submodule (Alg k) (Vec (Alg k) 6),finrank (Alg k) W≤2 ∧ exceptionalOutputCone M⊆W ∧
      ∀ p v,affineDim (nonzeroCentreEndpointFiber M p v)=3 → v∈W ∧ M.mapValue p∈W := by
  intro M
  obtain ⟨_,T,A,u,z,_,_,_,_,_,_,nz,_,vals,ker⟩ := sixOutput_movingRankOne E li two line gen small moving
  obtain ⟨W,rank,fibres⟩ := outputPlane A u z nz ker
  have sub : exceptionalQuadricOutputs M⊆W := by
    rintro y (rfl | ⟨⟨p,hp⟩,hd⟩)
    · exact W.zero_mem
    by_contra outside
    obtain ⟨x,rfl⟩ := T.surjective p
    have val : A (baseLineQuadraticValue x)=y := (vals x).symm.trans hp
    have inc : M.fiber y⊆({T x,-T x} : Set _) := by
      intro p hp
      obtain ⟨t,rfl⟩ := T.surjective p
      have eq : A (baseLineQuadraticValue t)=A (baseLineQuadraticValue x) := (vals t).symm.trans (hp.trans val.symm)
      rcases fibres x t (val ▸ outside) eq with rfl | rfl <;> simp
    have cap := affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite ((Set.toFinite _).subset inc))
    rw [hd] at cap
    norm_num at cap
  have closed : exceptionalOutputCone M⊆W := fun y hy ↦ (subspace_zeroLocus W).le
    (fun P inI ↦ hy P (fun z hz ↦ inI z (sub hz)))
  exact ⟨W,rank,closed,fun p v dim ↦
    (quaternaryCentre_exceptional M small p v dim).imp (closed ·) (closed ·)⟩

end SixOutputMovingLevels
end DimensionGrowth
