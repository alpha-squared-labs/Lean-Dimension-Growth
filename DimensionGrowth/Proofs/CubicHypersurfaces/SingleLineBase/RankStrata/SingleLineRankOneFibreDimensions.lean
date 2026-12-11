/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneRegularCentre
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.QuadricSystems.SingleLineQuadricEndpointGeometry
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.NonzeroCentreLevels
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointParameterCounts
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannIncidence
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! Geometric dimensions on the two endpoint opens of the rank-one quadric of the single-line
count with surface image. -/
@[expose] public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth.SingleLineRankOneQuadric
open SingleLineOrdinaryRuling
open ExceptionalFour (centreChart_covers)
variable {k : Type} [Field k] [IsAlgClosed k]

private theorem outputFibre_dimension (G : Poly k 4) (hom : G.IsHomogeneous 3) (v : Vec k 4) :
    dimAtMost ((normal G hom).fiber v) 2 := by
  let M := normal G hom
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (v 0) (n:=2) (by decide)
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (v 1) (n:=2) (by decide)
  let L : Vec k 4 →ₗ[k] Vec k 2 := LinearMap.funLeft k k (![0,1] : Fin 2 → Fin 4)
  have sur : Function.Surjective L := fun z ↦ ⟨![z 0,z 1,0,0],by funext i;fin_cases i <;> rfl⟩
  have rk := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at rk
  have plane (s t : k) : dimAtMost {x | L x=![s,t]} 2 := by
    convert affineLinearFibre_dimension L ![s,t] using 1
    omega
  apply dimAtMost_subset _ (dimAtMost_union (dimAtMost_union (plane a b) (plane a (-b)))
    (dimAtMost_union (plane (-a) b) (plane (-a) (-b))))
  intro x hx
  have vals : output x=v := (normal_value G hom x).symm.trans hx
  have x₀ : x 0=a ∨ x 0= -a := sq_eq_sq_iff_eq_or_eq_neg.mp ((congrFun vals 0).trans ha.symm)
  have x₁ : x 1=b ∨ x 1= -b := sq_eq_sq_iff_eq_or_eq_neg.mp ((congrFun vals 1).trans hb.symm)
  have eq (s t : k) (hs : x 0=s) (ht : x 1=t) : L x=![s,t] := by
    funext i;fin_cases i
    · exact hs
    · exact ht
  rcases x₀ with plus|minus <;> rcases x₁ with pos|neg
  · exact Or.inl (Or.inl (eq _ _ plus pos))
  · exact Or.inl (Or.inr (eq _ _ plus neg))
  · exact Or.inr (Or.inl (eq _ _ minus pos))
  · exact Or.inr (Or.inr (eq _ _ minus neg))

/-- Over the zero-x centre, the original two scalar coordinates
satisfy a nonzero curve equation and each normal fibre has dimension at most two. -/
theorem zeroX_fibre_dimension (G : Poly k 4) (hom : G.IsHomogeneous 3) (p v : Vec k 4) :
    dimAtMost {z ∈ twoEndpointFiber (normal G hom) p v | front z 1≠0 ∧
      ((back z 0+back z 1) • front z+back z 1 • p) 1=0} 3 := by
  classical
  let M := normal G hom
  let T := twoEndpointFiber M p v
  by_cases py : p 1=0
  · apply Or.inl (Set.eq_empty_iff_forall_notMem.mpr ?_)
    rintro z ⟨mem,left,van⟩
    exact (centreChart_covers p z mem.1 left van).1 py
  let W : Poly k 2 := (X 0+X 1)*C (v 1)+X 0*X 1*C (p 1^2)
  have nw : W≠0 := by
    intro zero
    have val (a b : k) : (a+b)*v 1+a*b*p 1^2=0 := by
      simpa [W] using congrArg (eval (![a,b] : Vec k 2)) zero
    have vzero : v 1=0 := by simpa using val 1 0
    exact pow_ne_zero 2 py (by simpa [vzero] using val 1 1)
  let A : Chart k 2 := ⟨[W],[]⟩
  have base : dimAtMost A.carrier 1 := by simpa [A,Chart.carrier] using hypersurface_dimAtMost (d:=1) nw
  let D := A.pullCoordinates (Fin.natAdd 4)
  let Z := T ∩ D.carrier
  obtain ⟨u,fam⟩ := twoEndpointFamily_complexity 4 4
  have cx : complexity T u := by
    have h := (fam k M).fibre (Fin.append p v)
    rw [endpointFamily_fibre,show front (Fin.append p v)=p from funext (Fin.append_left p v),
      show back (Fin.append p v)=v from funext (Fin.append_right p v)] at h
    exact h
  obtain ⟨b,hb⟩ := D.exists_bound
  apply dimAtMost_subset (T:=Z)
  · rintro z ⟨mem,_,van⟩
    refine ⟨mem,(A.pullCoordinates_mem ..).mpr ?_⟩
    have eq := congrFun (twoEndpoint_clearedCentre M p v mem) 1
    rw [normal_value,normal_value] at eq
    change (((back z 0+back z 1) • front z + back z 1 • p) 1)^2=
      -((back z 0+back z 1)*v 1+back z 0*back z 1*(p 1^2)) at eq
    rw [van,zero_pow (by decide : 2≠0),zero_eq_neg] at eq
    simpa [A,W,Chart.carrier,back] using eq
  apply incidence_dimension_over_tail (d:=1) (e:=2) Z ⟨_,cx.inter (Chart.complexity_carrier hb)⟩
    A.carrier base (fun z hz ↦ (A.pullCoordinates_mem ..).mp hz.2)
  intro a
  by_cases pos : a 0+a 1≠0
  · apply dimAtMost_subset _ (translatedFibre_dimAtMost M p (centreOutput v (M.mapValue p) a) (a 0) (a 1) pos (outputFibre_dimension G hom _))
    intro x hx
    have mem : Fin.append x a∈T := hx.1
    have eq := twoEndpoint_clearedCentre M p v mem
    rw [show front (Fin.append x a)=x from funext (Fin.append_left x a),
      show back (Fin.append x a)=a from funext (Fin.append_right x a)] at eq
    exact eq
  · apply Or.inl (Set.eq_empty_iff_forall_notMem.mpr ?_)
    intro x hx
    have mem : Fin.append x a∈T := hx.1
    apply pos
    simpa only [back,Function.comp_def,Fin.append_right] using right_ne_zero_of_mul mem.1

private theorem ordinary_or_proportional (G : Poly k 4) (hom : G.IsHomogeneous 3) (z : Vec k 8)
    (nz : (normal G hom).mapValue (front (n:=4) z)≠0) (large : 3≤affineDim (regular G hom (front (n:=4) z) (back (m:=4) z))) :
    z∈(projection G hom).ordinaryBase ∨ ∃ a : k,back (m:=4) z=a • (normal G hom).mapValue (front (n:=4) z) := by
  let B := projection G hom
  let p : Vec k 4 := front (n:=4) z
  let v : Vec k 4 := back (m:=4) z
  by_cases prop : v∈k ∙ (normal G hom).mapValue p
  · obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp prop
    exact Or.inr ⟨a,eq.symm⟩
  have np : B.P p≠0 := fun hp ↦ nz (B.base p hp)
  have a := regular_pencil G hom p v large 1 0
  have b := regular_pencil G hom p v large 1 1
  simp only [one_smul,zero_smul,add_zero,(projection G hom).cone_eval,map_add,(projection G hom).read] at a b
  obtain ⟨l,eq⟩ := SingleLineOrdinaryRuling.SquareProjection.conic_line np a b
  exact Or.inl ⟨⟨l,by rw [B.read];exact eq⟩,prop⟩

private theorem zeroBase_codim (G : Poly k 4) (hom : G.IsHomogeneous 3) :
    codimAtLeast {z : Vec k 8 | (normal G hom).mapValue (front (n:=4) z)=0 ∧ 3≤affineDim (regular G hom (front (n:=4) z) (back (m:=4) z))} 3 := by
  let B := projection G hom
  let A (i : Fin 2) : Poly k 4 := linearPullback B.P (X i)
  let U : DimensionGrowth.Chart k 4 := ⟨List.ofFn A,[]⟩
  let V : DimensionGrowth.Chart k 4 := ⟨[B.coneEquation],[]⟩
  have ker (x : Vec k 4) : x∈U.carrier ↔ x∈B.P.ker := by
    change (_ ∧ _) ↔ B.P x=0
    simp only [U,List.forall_mem_ofFn_iff,A,eval_linearPullback,eval_X,List.not_mem_nil,false_implies,implies_true,and_true,funext_iff,Pi.zero_apply]
  have rank := B.P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr B.ontoP,finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
  have small : dimAtMost U.carrier 2 := dimAtMost_subset (fun x hx ↦ (ker x).mp hx)
    (dimAtMost_of_affineDim_le (B.P.ker : Set (Vec k 4)) (by rw [subspace_affineDim,show finrank k B.P.ker=2 by omega]))
  have cut : dimAtMost V.carrier 3 := dimAtMost_subset (fun x hx ↦ hx.1 B.coneEquation (by simp [V])) (hypersurface_dimAtMost B.cone_nonzero)
  refine Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=5) (dimAtMost_subset ?_ (U.product_dimension V small cut))⟩
  intro z hz
  apply (U.product_mem V z).mpr
  change front (n:=4) z∈U.carrier ∧ back (m:=4) z∈V.carrier
  refine ⟨(ker _).mpr (binarySquare_eq_zero.mp (by rw [←B.read,hz.1,map_zero])),?_⟩
  have cone := regular_pencil G hom (front (n:=4) z) (back (m:=4) z) hz.2 1 0
  simpa [V,DimensionGrowth.Chart.carrier] using cone


def badBase (G : Poly k 4) (hom : G.IsHomogeneous 3) : Set (Vec k 8) :=
  {z | ∃ c : k,back (m:=4) z=c • (normal G hom).mapValue (front (n:=4) z)} ∪
  {z | (normal G hom).mapValue (front (n:=4) z)=0 ∧ 3≤affineDim (regular G hom (front (n:=4) z) (back (m:=4) z))}

theorem badBase_codim (G : Poly k 4) (hom : G.IsHomogeneous 3) :
    codimAtLeast (badBase G hom) 3 :=
  codimAtLeast_union (trilinear_proportional_codim (normal G hom)) (zeroBase_codim G hom)

theorem regular_alternatives (G : Poly k 4) (hom : G.IsHomogeneous 3) (z : Vec k 8)
    (large : 3≤affineDim (regular G hom (front (n:=4) z) (back (m:=4) z))) :
    z∈(projection G hom).ordinaryBase ∨ z∈badBase G hom := by
  by_cases zero : (normal G hom).mapValue (front (n:=4) z)=0
  · exact Or.inr (Or.inr ⟨zero,large⟩)
  exact (ordinary_or_proportional G hom z zero large).imp_right Or.inl

/-- For every retained pair of endpoints the fibre has dimension at most
three. A three-dimensional fibre costs at least two joint base conditions. -/
theorem masked_fibre_dimensions (G : Poly k 4) (hom : G.IsHomogeneous 3) :
    let M := normal G hom
    let S := fun p v ↦ {z ∈ twoEndpointFiber M p v | front z 1≠0 ∧ (front z+p) 1≠0}
    (∀ p v,dimAtMost (S p v) 3) ∧ codimAtLeast {z : Vec k (4+4) | 3≤affineDim (S (front (n:=4) z) (back (m:=4) z))} 2 := by
  intro M S
  obtain ⟨a,ordinary⟩ := SquareProjection.ordinaryBase_size
  let B := projection G hom
  have cover (p v : Vec k 4) : S p v⊆{z ∈ twoEndpointFiber M p v | front z 1≠0 ∧
      ((back z 0+back z 1) • front z+back z 1 • p) 1=0}∪regular G hom p v := by
    rintro z ⟨hz,op,_⟩
    by_cases zero : ((back z 0+back z 1) • front z+back z 1 • p) 1=0
    · exact Or.inl ⟨hz,op,zero⟩
    · exact Or.inr ⟨hz,zero⟩
  refine ⟨fun p v ↦ dimAtMost_subset (cover p v) (dimAtMost_union (zeroX_fibre_dimension G hom p v)
    (regular_dimension_le G hom p v)),?_⟩
  have bad := codim_subset Set.Subset.rfl (badBase_codim G hom) (by decide : 2≤3)
  apply codim_subset _ (codimAtLeast_union (centreX_occurrence_codim G hom) (codimAtLeast_union (ordinary k M B).2 bad)) le_rfl
  intro z high
  by_cases hit : ∃ q∈twoEndpointFiber M (front (n:=4) z) (back (m:=4) z),front q 1≠0 ∧
    ((back q 0+back q 1) • front q+back q 1 • front (n:=4) z) 1=0
  · exact Or.inl hit
  apply Or.inr
  apply regular_alternatives G hom z
  exact high.trans (affineDim_mono (fun q h ↦ (cover _ _ h).resolve_left (fun yes ↦ hit ⟨q,yes⟩)))

end DimensionGrowth.SingleLineRankOneQuadric
