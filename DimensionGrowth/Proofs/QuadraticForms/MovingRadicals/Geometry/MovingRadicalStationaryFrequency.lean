/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalStationaryShift
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilSplitModelExtension
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.NormalFrameProjection
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums

/-! At a zero centre with free scalar, the extra flat-ratio test constrains
one of the two normal frequencies independently of the stationary shift. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.MovingRadical
variable {k : Type} [Field k] {N r : ℕ}

private def pairDot : Poly k ((N+2)+(N+2)) :=
  ∑ i : Fin (N+2), X (i.natAdd (N+2))*X (i.castAdd (N+2))

private theorem pairDot_eval (z : Vec k ((N+2)+(N+2))) :
    eval z pairDot=dot (back (m:=N+2) z) (front (n:=N+2) z) := by simp [pairDot,dot,front,back]

set_option maxHeartbeats 1400000 in
/-- The two supports for free tangential scalar, before choosing the character.
The full ratio sum has codimension at least N+r+1 in the joint coordinates. -/
theorem stationaryFrequencySupports (N : ℕ) : ∃ B : ℕ,∀ (k : Type) [Field k] [Fintype k]
    [NeZero (2:k)] [NeZero (3:k)] (_size : 3≤Fintype.card k) (P : Pencil k N) (F : Poly k (N+2))
    (_hom : F.IsHomogeneous 3),
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ r, 0<r → ∀ I : Fin r ↪ Fin N,
    ∃ V S : Set (Vec (Alg k) ((N+2)+(N+2))), complexity V B ∧ codimAtLeast V N ∧
      complexity S B ∧ codimAtLeast S (N+r+1) ∧ ∀ h w : Vec k (N+2),
      front (m:=N) (n:=2) w=0 → geomGrid V (Fin.append h w) ∧
      (((P.matrix (back h)).submatrix I I).det≠0 → front (m:=N) (n:=2) (gradientAt F h)=0 →
        dot w h=0 → geomGrid S (Fin.append h w)) := by
  let n := (N+2)+(N+2)
  let a := n+(n+1)+1
  let c := n+((N+2)+(N+N+3)+1)
  let d := n+2+1
  let e := a+c+a*c
  refine ⟨max a (e+d+e*d),?_⟩
  intro k _ _ _ _ sz P F hom model r pos I
  let ι := algebraMap k (Alg k)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (2:k))⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (3:k))⟩
  let Q := P.mapCoefficients ι
  let G := map ι F
  have hmodel (x : Vec (Alg k) N) (t : Vec (Alg k) 2) :
      eval (Fin.append x t) G=quad (Q.matrix t) x+dot (fun i ↦ eval t (Q.b i)) x+eval t Q.C := by
    have eq := P.splitModel_baseChange sz hom (fun z ↦ (congrArg (fun y ↦ eval y F)
      (show Fin.append (front (m:=N) (n:=2) z) (back z)=z from Fin.append_castAdd_natAdd)).symm.trans (model _ _)) ι (Fin.append x t)
    simpa only [show front (n:=2) (Fin.append x t)=x from funext (Fin.append_left x t),
      show back (m:=N) (Fin.append x t)=t from funext (Fin.append_right x t)] using eq
  let A := {h : Vec (Alg k) (N+2) | ((Q.matrix (back h)).submatrix I I).det≠0 ∧ front (m:=N) (n:=2) (gradientAt G h)=0}
  obtain ⟨ca,da⟩ := stationaryShifts Q (hom.map ι) hmodel I
  change complexity A _ at ca
  change dimAtMost A (2+(N-r):ℕ) at da
  let L := LinearMap.funLeft (Alg k) (Alg k) (Fin.castAdd (N+2) : Fin (N+2) → Fin n)
  let J := LinearMap.funLeft (Alg k) (Alg k) (fun i : Fin N ↦ (i.castAdd 2).natAdd (N+2))
  let V : Set (Vec (Alg k) n) := J.ker
  have vcomplex : complexity V a := quadricZeroCentre_linearSpace_complexity J.ker
  have onto : Function.Surjective J := fun v ↦ ⟨Fin.append (0:Vec (Alg k) (N+2)) (Fin.append v (0:Vec (Alg k) 2)),
    funext fun i ↦ (Fin.append_right ..).trans (Fin.append_left _ _ i)⟩
  have dims := J.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dims
  have vc : codimAtLeast V N := Or.inr ⟨by dsimp [n]; omega, by
    change affineDim (J.ker : Set (Vec (Alg k) n))≤↑(n-N)
    rw [subspace_affineDim]; exact_mod_cast (show finrank (Alg k) J.ker≤n-N by omega)⟩
  let T : Chart (Alg k) n := ⟨[pairDot],[]⟩
  have ct : T.bounded 2 := by
    refine ⟨by simp [T],?_⟩
    intro f hf
    obtain rfl : f=pairDot := by simpa [T] using hf
    exact (totalDegree_finsetSum ..).trans (Finset.sup_le fun i _ ↦ (totalDegree_mul ..).trans
      (Nat.add_le_add (totalDegree_X _).le (totalDegree_X _).le))
  let S := (V ∩ (L ⁻¹' A)) ∩ T.carrier
  have fit : r≤N := by simpa using Fintype.card_le_of_injective I I.injective
  have cc : complexity (L ⁻¹' A) c := (complexity_linearPullback L ca).enlarge (by dsimp [c]; omega)
  have cs : complexity S (e+d+e*d) := (vcomplex.inter cc).inter (Chart.complexity_carrier ct)
  have flat {z : Vec (Alg k) n} (hz : z∈T.carrier) : dot (back (m:=N+2) z) (front (n:=N+2) z)=0 :=
    (pairDot_eval z).symm.trans (hz.1 _ (List.mem_singleton_self _))
  have ds := incidence_dimension_over_head (a:=2+(N-r)) (d:=1) S cs A da (fun _ hz ↦ hz.1.2) (by
    intro h
    by_cases inA : h∈A
    swap
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ inA (by
        have hh : L (Fin.append h w)=h := funext (Fin.append_left h w)
        exact hh ▸ hw.1.2))
    let p := back (m:=N) (n:=2) h
    have np : p≠0 := by
      intro zero
      let : NeZero r := ⟨by omega⟩
      apply inA.1
      change ((Q.matrix p).submatrix I I).det=0
      rw [zero]; simp [Pencil.matrix]
    let H := (dotProductEquiv (Alg k) (Fin 2) p).ker
    have dimH : finrank (Alg k) H+1=2 := by
      simpa only [finrank_fin_fun] using (dotProductEquiv (Alg k) _ p).finrank_ker_add_one_of_ne_zero
        ((dotProductEquiv (Alg k) _).map_ne_zero_iff.mpr np)
    let embed := (splitEndpointCoordinates (Alg k) N 2).symm.toLinearMap.comp
      (LinearMap.inr (Alg k) (Vec (Alg k) N) (Vec (Alg k) 2))
    apply dimAtMost_subset (T:=(H.map embed : Set _))
    · intro w hw
      have v0 : front (m:=N) (n:=2) w=0 := funext fun i ↦
        (Fin.append_right h w (i.castAdd 2)).symm.trans (congrFun (show J (Fin.append h w)=0 from hw.1.1) i)
      have dot0 := flat hw.2
      rw [show back (m:=N+2) (Fin.append h w)=w from funext (Fin.append_right h w),
        show front (n:=N+2) (Fin.append h w)=h from funext (Fin.append_left h w)] at dot0
      have split : dot w h=dot (front (m:=N) (n:=2) w) (front (m:=N) (n:=2) h)+dot (back (m:=N) w) p :=
        (congrArg (dot w) (show Fin.append (front (n:=2) h) p=h from Fin.append_castAdd_natAdd)).symm.trans (dot_append w _ _)
      rw [split,v0] at dot0
      refine ⟨back (m:=N) w,?_,?_⟩
      · change p ⬝ᵥ back (m:=N) w=0
        rw [dotProduct_comm]; simpa [dot] using dot0
      · change Fin.append 0 (back (m:=N) w)=w
        rw [←v0]; exact Fin.append_castAdd_natAdd
    · exact Or.inr ⟨_,subspace_affineDim _,by exact_mod_cast (Submodule.finrank_map_le embed H).trans (by omega : finrank (Alg k) H≤1)⟩)
  refine ⟨V,S,vcomplex.enlarge (le_max_left ..),vc,cs.enlarge (le_max_right ..),Or.inr ⟨by omega,?_⟩,?_⟩
  · rw [show n-(N+r+1)=2+(N-r)+1 by dsimp [n];omega]
    exact affineDim_le_of_dimAtMost ds
  intro h w v0
  let z := extendVec ι (Fin.append h w)
  have first : L z=extendVec ι h := funext fun i ↦ congrArg ι (Fin.append_left h w i)
  have second : back (m:=N+2) z=extendVec ι w := funext fun i ↦ congrArg ι (Fin.append_right h w i)
  have vhit : z∈V := by
    change J z=0
    funext i
    change ι (Fin.append h w ((i.castAdd 2).natAdd (N+2)))=0
    rw [Fin.append_right,show w (i.castAdd 2)=0 from congrFun v0 i,map_zero]
  refine ⟨vhit,fun minor grad eq ↦ ⟨⟨vhit,?_⟩,?_⟩⟩
  · change L z∈A
    rw [first]
    have mat : Q.matrix (back (m:=N) (extendVec ι h))=(P.matrix (back h)).map ι := by
      ext i j
      exact ((map_add ι _ _).trans (congrArg₂ (·+·) (map_mul ι _ _) (map_mul ι _ _))).symm
    refine ⟨?_,funext fun i ↦ ?_⟩
    · rw [mat]; change (((P.matrix (back h)).submatrix I I).map ι).det≠0
      exact (ι.map_det ((P.matrix (back h)).submatrix I I)) ▸ (map_ne_zero ι).mpr minor
    · change eval (extendVec ι h) (pderiv (i.castAdd 2) (map ι F))=0
      rw [pderiv_map,show extendVec ι h=ι ∘ h from rfl,←MvPolynomial.map_eval]
      exact (congrArg ι (congrFun grad i)).trans (map_zero ι)
  · change (∀ f∈[pairDot],eval z f=0) ∧ (∀ f∈([] : List (Poly (Alg k) n)),eval z f≠0)
    simp only [List.mem_singleton,forall_eq,List.not_mem_nil, false_implies,forall_const,and_true,pairDot_eval]
    change dot (back (m:=N+2) z) (L z)=0
    rw [first,second]
    change (∑ i,ι (w i)*ι (h i))=0
    rw [←ι.map_zero,←eq]; simp [dot]

end DimensionGrowth.MovingRadical
