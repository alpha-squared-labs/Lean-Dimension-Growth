/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryParameters
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.ZeroCentreFiniteBase
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! Uniform supports of the positive-dimensional and two-dimensional
singular binary fibres in their twelve original base parameters. -/

@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel

variable {k : Type} [Field k] [IsAlgClosed k] (M : SixPolarBinaryModel k)

private theorem centreParameterSources (active : M.factor≠0) (P : Poly k 3) (nz : P≠0) (hom : P.IsHomogeneous 2) :
    ∃ A B : Set (Vec k (3+3)),complexity A 34 ∧ complexity B 34 ∧ dimAtMost A 5 ∧ dimAtMost B 4 ∧
      ∀ p t : Vec k 3,M.factor t=0 → Fin.append p t∈A ∧
        ((eval p P=0 ∨ M.ternary.mapValue t=0) → Fin.append p t∈B) := by
  let U : Chart k 3 := ⟨[],[]⟩
  let L : Chart k 3 := ⟨[functionalPolynomial M.factor],[]⟩
  let V : Chart k 3 := ⟨[P],[]⟩
  let Z : Chart k 3 := ⟨List.ofFn M.ternary.outputs,[]⟩
  have all : U.carrier=Set.univ := by ext;simp [U,Chart.carrier]
  have lin (t) : t∈L.carrier ↔ M.factor t=0 := by simp [L,Chart.carrier,eval_functionalPolynomial]
  have quad (p) : p∈V.carrier ↔ eval p P=0 := by simp [V,Chart.carrier]
  have zeros (t) : t∈Z.carrier ↔ M.ternary.mapValue t=0 := by
    simp only [Z,Chart.carrier,Set.mem_ofPred_eq,List.forall_mem_ofFn_iff,List.not_mem_nil,false_implies,implies_true,and_true]
    exact funext_iff.symm
  have ua : dimAtMost U.carrier 3 := all ▸ Or.inr ⟨3,affineDim_univ 3,by decide⟩
  have la : dimAtMost L.carrier 2 := by
    simpa [L,Chart.carrier] using hypersurface_dimAtMost (d:=2) (F:=functionalPolynomial M.factor) (fun zero ↦
      active (LinearMap.ext (fun x ↦ by rw [←eval_functionalPolynomial,zero,map_zero];rfl)))
  have va : dimAtMost V.carrier 2 := by simpa [V,Chart.carrier] using hypersurface_dimAtMost (d:=2) nz
  have za : dimAtMost Z.carrier 1 := dimAtMost_subset (T:=M.ternary.fiber 0) (fun t ht ↦ (zeros t).mp ht)
    (normalForms_finiteBase_zeroFiber_dimAtMost M.ternary (fiveTernary_base_subsingleton M.ternary (by decide)).finite)
  have bu : U.bounded 5 := by simp [U,Chart.bounded]
  have bl : L.bounded 5 := by
    simp only [L,Chart.bounded,List.length_singleton,List.length_nil,Nat.add_zero,List.append_nil,List.mem_singleton,forall_eq]
    exact ⟨by decide,(functionalPolynomial_hom M.factor).totalDegree_le.trans (by decide)⟩
  have bv : V.bounded 5 := by
    simp only [V,Chart.bounded,List.length_singleton,List.length_nil,Nat.add_zero,List.append_nil,List.mem_singleton,forall_eq]
    exact ⟨by decide,hom.totalDegree_le.trans (by decide)⟩
  have bz : Z.bounded 5 := by
    refine ⟨by simp [Z],?_⟩
    intro g member
    obtain ⟨i,rfl⟩ : ∃ i,M.ternary.outputs i=g := List.mem_ofFn.mp (show g∈List.ofFn M.ternary.outputs from by simpa only [Z,List.append_nil] using member)
    exact (M.ternary.quadratic i).totalDegree_le.trans (by decide)
  have product {C D : Chart k 3} (c : C.bounded 5) (d : D.bounded 5) : complexity (C.product D).carrier 17 :=
    Chart.complexity_carrier (Chart.bounded_meet (C.bounded_pullCoordinates c _) (D.bounded_pullCoordinates d _))
  have pair {C D : Chart k 3} {p t : Vec k 3} (pC : p∈C.carrier) (tD : t∈D.carrier) : Fin.append p t∈(C.product D).carrier := by
    apply (Chart.product_mem ..).mpr
    simpa only [Function.comp_def,Fin.append_left,Fin.append_right] using And.intro pC tD
  refine ⟨(U.product L).carrier,(V.product L).carrier∪(U.product Z).carrier,(product bu bl).enlarge (by decide),
    complexity_union_add (product bv bl) (product bu bz),U.product_dimension L (d:=3) (e:=2) ua la,
    dimAtMost_union (V.product_dimension L (d:=2) (e:=2) va la) (U.product_dimension Z (d:=3) (e:=1) ua za),?_⟩
  intro p t live
  have up : p∈U.carrier := all ▸ Set.mem_univ _
  exact ⟨pair up ((lin t).mpr live),fun alt ↦ alt.elim (fun hit ↦ Or.inl (pair ((quad p).mpr hit) ((lin t).mpr live)))
    (fun hit ↦ Or.inr (pair up ((zeros t).mpr hit)))⟩

/-- In the twelve original base coordinates (p,v,h,w), only a bounded
codimension-four set carries positive-dimensional singular fibres.
A second bounded set, of codimension six, carries all surface fibres.
These sets are chosen simultaneously and do not depend on the character. -/
theorem singularDomain_strata :
    ∃ B : ℕ,∀ (k : Type) [Field k] [IsAlgClosed k] (M : SixPolarBinaryModel k), M.factor≠0 →
      ∃ E₄ E₆ : Set (Vec k 12), complexity E₄ B ∧ codimAtLeast E₄ 4 ∧ complexity E₆ B ∧ codimAtLeast E₆ 6 ∧
        ∀ (p : Vec k 3) (v : Vec k 5) (h w : Vec k 2),
          dimAtMost (M.singularDomain p v h w) 2 ∧
          (joinedBase p v h w∉E₄ → dimAtMost (M.singularDomain p v h w) 0) ∧
          (joinedBase p v h w∉E₆ → dimAtMost (M.singularDomain p v h w) 1) := by
  obtain ⟨b,images⟩ := parametrizedImage_complexity 6 4 (12+5) 34 6
  obtain ⟨B₄,cover₄⟩ := largeFibreCover 12 5 b 8 0
  obtain ⟨B₆,cover₆⟩ := largeFibreCover 12 5 b 6 1
  refine ⟨max B₄ B₆,?_⟩
  intro k _ _ M active
  obtain ⟨P,nz,hom,small⟩ := M.singularNonzeroCentre_dimension active
  obtain ⟨A,B,cA,cB,dA,dB,points⟩ := M.centreParameterSources active P nz hom
  obtain ⟨F,deg,recover⟩ := M.singularParameter_polynomials
  let IA := parametrizedImage A F
  let IB := parametrizedImage B F
  have da : dimAtMost IA 9 := dimAtMost_of_affineDim_le _ ((parametrizedImage_dimension A F).trans
    (add_le_add (affineDim_le_of_dimAtMost (d:=5) dA) (le_rfl : (4:WithBot ℕ∞)≤4)))
  have db : dimAtMost IB 8 := dimAtMost_of_affineDim_le _ ((parametrizedImage_dimension B F).trans
    (add_le_add (affineDim_le_of_dimAtMost (d:=4) dB) (le_rfl : (4:WithBot ℕ∞)≤4)))
  obtain ⟨E₄,ce,low,sub⟩ := cover₄ k IA (images k A F cA deg) da
  obtain ⟨E₆,cf,mid,top⟩ := cover₆ k IB (images k B F cB deg) db
  refine ⟨E₄,E₆,ce.enlarge (le_max_left ..),Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=8) low⟩,
    cf.enlarge (le_max_right ..),Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=6) mid⟩,?_⟩
  intro p v h w
  let X := M.singularDomain p v h w
  let y := joinedBase p v h w
  let S := {z | Fin.append y z∈IA}
  let T := {z | Fin.append y z∈IB}
  have inside (z) (hz : z∈X) : z∈S ∧ ((eval p P=0 ∨ z∈zeroCentreEndpointFiber M.ternary p v) → z∈T) := by
    obtain ⟨t,σ,ρ,killed,rec,ifZero⟩ := M.singularDomain_parameters p v h w hz
    have eq := (recover p t σ ρ h).trans rec
    have keep := points p t killed
    refine ⟨⟨Fin.append p t,keep.1,Fin.append (![σ,ρ]:Vec k 2) h,eq⟩,?_⟩
    intro alt
    exact ⟨Fin.append p t,keep.2 (alt.imp_right ifZero),Fin.append (![σ,ρ]:Vec k 2) h,eq⟩
  refine ⟨dimAtMost_subset (fun _ hz ↦ hz.1) (fiveTernary_twoEndpoint_dimension M.ternary (by decide) p v),?_,?_⟩
  · intro off
    have bound : dimAtMost S 0 := by by_contra bad;exact off (sub bad)
    exact dimAtMost_subset (fun z hz ↦ (inside z hz).1) bound
  · intro off
    have bound : dimAtMost T 1 := by by_contra bad;exact off (top bad)
    by_cases pp : eval p P=0
    · exact dimAtMost_subset (fun z hz ↦ (inside z hz).2 (Or.inl pp)) bound
    let U := X∩nonzeroCentreEndpointFiber M.ternary p v
    apply dimAtMost_subset (T:=U∪T) _ (dimAtMost_union (small p v h w pp) bound)
    intro z hz
    have ont : z∈twoEndpointFiber M.ternary p v := hz.1
    rw [twoEndpointFiber_splitCentre] at ont
    exact ont.elim (fun live ↦ Or.inl ⟨hz,live⟩) (fun zero ↦ Or.inr ((inside z hz).2 (Or.inr zero)))

end DimensionGrowth.SixPolarBinaryModel
