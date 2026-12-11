/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourCentres
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.NonzeroCentreLevels
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointParameterCounts
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannIncidence
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! Geometric dimensions on the two endpoint opens for the exceptional four-output model. -/
public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth.ExceptionalFour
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

/-- Nonopposite scalars and a nonzero second coordinate of the
translated centre leave at most two parameters. -/
theorem nonzeroY_fibre_dimension (G : Poly k 4) (hom : G.IsHomogeneous 3) (p v : Vec k 4) :
    dimAtMost {z ∈ twoEndpointFiber (normal G hom) p v |
      ((back z 0+back z 1) • front z + back z 1 • p) 1≠0} 2 := by
  let M := normal G hom
  let A : Chart k 2 := ⟨[],[]⟩
  have all : A.carrier=Set.univ := by ext; simp [A,Chart.carrier]
  have base : dimAtMost A.carrier 2 := by rw [all];exact Or.inr ⟨2,affineDim_univ 2,le_rfl⟩
  apply dimAtMost_subset _ (endpointCentre_cut_dimension (d:=2) (e:=0) M p v 1 A base ?_)
  · rintro z ⟨hz,ny⟩
    let x : Vec k 4 := front z
    let a : Vec k 2 := back z
    have centre := twoEndpoint_clearedCentre M p v hz
    have read : M.mapValue ((a 0+a 1) • x+a 1 • p)=centreOutput v (M.mapValue p) a := centre
    have live : centreOutput v (M.mapValue p) a 1≠0 := by
      rw [←read,normal_value];exact pow_ne_zero 2 ny
    rw [←show Fin.append x a=z from Fin.append_castAdd_natAdd]
    exact (Chart.meet_mem ..).mpr ⟨(centreLevelChart_mem M p v 1 x a).mpr
      ⟨read,right_ne_zero_of_mul hz.1,live⟩,(A.pullCoordinates_mem ..).mpr (all ▸ Set.mem_univ _)⟩
  · intro a _ nonzero
    let w := centreOutput v (M.mapValue p) a
    apply dimAtMost_zero_of_finite
    refine (openFibre_four w).1.subset fun x hx ↦ ?_
    have eq : output x=w := (normal_value G hom x).symm.trans hx
    refine ⟨?_,eq⟩
    intro zero
    apply nonzero
    change w 1=0
    rw [←eq];change x 1^2=0;rw [zero];norm_num

/-- Over the zero-y centre, the original two scalar coordinates
satisfy a nonzero curve equation and each normal fibre has dimension at most two. -/
theorem zeroY_fibre_dimension (G : Poly k 4) (hom : G.IsHomogeneous 3) (p v : Vec k 4) :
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

/-- The masked fibre has dimension at most three. Dimension three forces a zero-y
centre and therefore costs two conditions in the original displacement and output frequency. -/
theorem masked_fibre_dimensions (G : Poly k 4) (hom : G.IsHomogeneous 3) :
    let M := normal G hom
    let S := fun p v ↦ {z ∈ twoEndpointFiber M p v | front z 1≠0 ∧ (front z+p) 1≠0}
    (∀ p v,dimAtMost (S p v) 3) ∧ codimAtLeast {z : Vec k (4+4) | 3≤affineDim (S (front z) (back z))} 2 := by
  intro M S
  let base := fun (p : Vec k 4) (z : Vec k (4+2)) ↦ ((back z 0+back z 1) • front z+back z 1 • p) 1
  constructor
  · intro p v
    apply dimAtMost_subset _ (dimAtMost_union (zeroY_fibre_dimension G hom p v)
      (dimAtMost_of_affineDim_le _ ((affineDim_le_of_dimAtMost (nonzeroY_fibre_dimension G hom p v)).trans (by norm_num : (2:WithBot ℕ∞)≤3))))
    rintro z ⟨hz,hy,_⟩
    by_cases zero : base p z=0
    · exact Or.inl ⟨hz,hy,zero⟩
    · exact Or.inr ⟨hz,zero⟩
  refine codim_subset ?_ (centreY_occurrence_codim G hom) le_rfl
  rintro z high
  by_contra outside
  have sub : S (front z) (back z) ⊆ {q ∈ twoEndpointFiber M (front z) (back z) | base (front z) q≠0} := by
    rintro q ⟨hq,hy,_⟩
    exact ⟨hq,fun zero ↦ outside ⟨q,hq,hy,zero⟩⟩
  have upper := (affineDim_mono sub).trans (affineDim_le_of_dimAtMost (nonzeroY_fibre_dimension G hom (front z) (back z)))
  exact (by decide : ¬(3:WithBot ℕ∞)≤2) (high.trans upper)

end DimensionGrowth.ExceptionalFour
