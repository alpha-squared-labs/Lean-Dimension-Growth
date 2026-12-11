/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryProportionalSupport
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareCentreTrace
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! On the nonproportional ruling of a square centre the zero-residual
trace costs O(q) unless three independent original twisting frequencies
vanish. The resulting joint exceptional locus has codimension six. -/

public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

private def ruledTwists {R : Type} [CommRing R] (z : Vec R ((3+2)+(5+3))) : Vec R 3 :=
  let p : Vec R 3 := front (n:=2) (front z)
  let mδ : Vec R 2 := back (m:=3) (front z)
  let c : Vec R 5 := front (n:=3) (back z)
  let l : Vec R 3 := back (m:=5) (back z)
  let m := ∑ i,c i*ternarySquareCentreMap p i
  let h := c 3*p 0+c 4*p 1
  ![m,(∑ i,l i*p i)-mδ 0*m+mδ 1*h,l 2-mδ 0*h]

private def ruledParameters {R : Type} [CommRing R] (z : Vec R ((3+2)+(5+3))) : Vec R (8+8) :=
  let p : Vec R 3 := front (n:=2) (front z)
  let mδ : Vec R 2 := back (m:=3) (front z)
  Fin.append (Fin.append p ![mδ 0*p 0^2,mδ 0*p 0*p 1,mδ 0*p 1^2,
    (p 2*mδ 0+mδ 1)*p 0,(p 2*mδ 0+mδ 1)*p 1]) (back z)

private theorem ruledTwists_map {R E : Type} [CommRing R] [CommRing E] (φ : R →+* E)
    (z : Vec R ((3+2)+(5+3))) (i : Fin 3) :
    φ (ruledTwists z i)=ruledTwists (φ ∘ z) i := by
  fin_cases i <;> simp [ruledTwists,ternarySquareCentreMap,front,back,Fin.sum_univ_succ]

private theorem ruledParameters_map {R E : Type} [CommRing R] [CommRing E] (φ : R →+* E)
    (z : Vec R ((3+2)+(5+3))) (i : Fin (8+8)) :
    φ (ruledParameters z i)=ruledParameters (φ ∘ z) i := by
  cases i using Fin.addCases with
  | right j => simp only [ruledParameters,Fin.append_right];rfl
  | left j =>
    change Fin (3+5) at j
    cases j using Fin.addCases with
    | left j => simp only [ruledParameters,Fin.append_left];rfl
    | right j =>
      simp only [ruledParameters,Fin.append_left,Fin.append_right]
      fin_cases j <;> simp [front,back]

private def ruledChart (k : Type) [Field k] (i : Fin 2) : Chart k 13 :=
  ⟨List.ofFn (fun j ↦ map (Int.castRingHom k) (ruledTwists (X : Fin 13 → Poly ℤ 13) j)),
    [X ((i.castSucc.castAdd 2).castAdd 8)]⟩

/-- The two charts cover all nonzero binary displacements. The exceptional
top support retains the original eight base and eight twisting coordinates. -/
def squareNonproportionalSupport (k : Type) [Field k] (i : Fin 2) : Set (Vec k (8+8)) :=
  parametrizedImage (ruledChart k i).carrier (fun j ↦ rename (Fin.castAdd 0)
    (map (Int.castRingHom k) (ruledParameters (X : Fin 13 → Poly ℤ 13) j)))

private theorem ruledChart_mem {k : Type} [Field k] (i : Fin 2) (z : Vec k ((3+2)+(5+3))) :
    z∈(ruledChart k i).carrier ↔ ruledTwists z=0 ∧ z ((i.castSucc.castAdd 2).castAdd 8)≠0 := by
  let φ := (eval z).comp (map (Int.castRingHom k))
  have val (j : Fin 3) : eval z (map (Int.castRingHom k) (ruledTwists X j))=ruledTwists z j := by
    simpa [φ,Function.comp_def] using ruledTwists_map φ (X : Fin 13 → Poly ℤ 13) j
  change (∀ f∈List.ofFn _,eval z f=0) ∧ (∀ f∈[X ((i.castSucc.castAdd 2).castAdd 8)],eval z f≠0) ↔ _
  simp only [List.mem_ofFn,List.mem_singleton,forall_exists_index,forall_apply_eq_imp_iff,
    forall_eq,eval_X,funext_iff,Pi.zero_apply,val]

private theorem ruledChart_complexity : ∃ b,∀ (k : Type) [Field k] (i : Fin 2),complexity (ruledChart k i).carrier b := by
  let P := ruledTwists (X : Fin 13 → Poly ℤ 13)
  let d := Finset.univ.sup (fun j ↦ (P j).totalDegree)
  refine ⟨13+(4+d)+1,fun k _ i ↦ Chart.complexity_carrier (b:=4+d) ?_⟩
  refine ⟨by simp [ruledChart],?_⟩
  intro f mem
  simp only [ruledChart,List.mem_append,List.mem_ofFn,List.mem_singleton] at mem
  rcases mem with ⟨j,rfl⟩|rfl
  · change (map (Int.castRingHom k) (P j)).totalDegree≤4+d
    rw [totalDegree]
    exact (Finset.sup_mono (support_map_subset _ _)).trans ((Finset.le_sup (f:=fun j ↦ (P j).totalDegree)
      (Finset.mem_univ j)).trans (by omega))
  · rw [totalDegree_X];omega

theorem fiveTernary_nonproportional_zeroSupport : ∃ B,∀ (k : Type) [Field k] [IsAlgClosed k] (i : Fin 2),
    complexity (squareNonproportionalSupport k i) B ∧ codimAtLeast (squareNonproportionalSupport k i) 6 := by
  obtain ⟨b,source⟩ := ruledChart_complexity
  let Q := ruledParameters (X : Fin 13 → Poly ℤ 13)
  let d := Finset.univ.sup (fun i ↦ (Q i).totalDegree)
  obtain ⟨B,cover⟩ := parametrizedImage_complexity 13 0 16 b d
  refine ⟨B,fun k _ _ i ↦ ⟨cover k _ _ (source k i) (fun j ↦ ?_),Or.inr ⟨by decide,?_⟩⟩⟩
  · refine (totalDegree_rename_le ..).trans ?_
    change (map (Int.castRingHom k) (Q j)).totalDegree≤d
    rw [totalDegree]
    exact (Finset.sup_mono (support_map_subset _ _)).trans (Finset.le_sup (f:=fun j ↦ (Q j).totalDegree) (Finset.mem_univ j))
  · have base : dimAtMost (Set.univ : Set (Vec k 5)) 5 := dimAtMost_of_affineDim_le _ (by rw [affineDim_univ])
    have dim := incidence_dimension_over_head (m:=5) (n:=8) (a:=5) (d:=5) (ruledChart k i).carrier (source k i)
      _ base (fun _ _ ↦ Set.mem_univ _) (fun y ↦ ?_)
    · apply (parametrizedImage_dimension _ _).trans
      simpa only [Nat.cast_zero,add_zero] using (affineDim_le_of_dimAtMost (d:=10) dim)
    · let p : Vec k 3 := front (n:=2) y
      let mδ : Vec k 2 := back (m:=3) y
      have test (w : Vec k 8) : Fin.append y w∈(ruledChart k i).carrier ↔
          squareCentrePhaseCoefficientMap p (mδ 0) (mδ 1) w=0 ∧ p i.castSucc≠0 := by
        rw [ruledChart_mem]
        simp only [ruledTwists,show front (Fin.append y w)=y from funext (Fin.append_left y w),
          show back (Fin.append y w)=w from funext (Fin.append_right y w),Fin.append_left]
        rfl
      by_cases nz : p i.castSucc≠0
      · have active : p 0≠0 ∨ p 1≠0 := by fin_cases i <;> tauto
        rcases fiveTernary_exceptionalPhaseCoefficient_codim p active (mδ 0) (mδ 1) with empty|⟨_,bound⟩
        · exact Or.inl (Set.subset_empty_iff.mp (empty ▸ (show _ ⊆ {w | squareCentrePhaseCoefficientMap p (mδ 0) (mδ 1) w=0}
            from fun w hw ↦ ((test w).mp hw).1)))
        · exact dimAtMost_subset (fun w hw ↦ ((test w).mp hw).1) (dimAtMost_of_affineDim_le _ bound)
      · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ nz ((test w).mp hw).2)

private theorem ruledSupport_mem {k E : Type} [Field k] [Field E] (φ : k →+* E) (i : Fin 2)
    (p : Vec k 3) (μ δ : k) (w : Vec k (5+3)) (nz : p i.castSucc≠0)
    (zero : squareCentrePhaseCoefficientMap p μ δ w=0) :
    extendVec φ (Fin.append (Fin.append p (squareCentreFrequency p μ δ)) w)∈squareNonproportionalSupport E i := by
  let y := Fin.append p ![μ,δ]
  let z := Fin.append y w
  have head : front z=y := funext (Fin.append_left y w)
  have tail : back z=w := funext (Fin.append_right y w)
  have hp : front y=p := funext (Fin.append_left p ![μ,δ])
  have hm : back y=![μ,δ] := funext (Fin.append_right p ![μ,δ])
  have lifted : ruledTwists z=0 := by
    simp only [ruledTwists,head,tail,hp,hm]
    exact zero
  have source : φ ∘ z∈(ruledChart E i).carrier := by
    apply (ruledChart_mem ..).mpr
    refine ⟨funext fun j ↦ ?_,(map_ne_zero φ).mpr ?_⟩
    · rw [←ruledTwists_map,lifted,Pi.zero_apply,map_zero,Pi.zero_apply]
    · simpa only [z,y,Fin.append_left] using nz
  refine ⟨φ ∘ z,source,Fin.elim0,funext fun j ↦ ?_⟩
  let θ := (eval (φ ∘ z)).comp (map (Int.castRingHom E))
  have ev : eval (φ ∘ z) (map (Int.castRingHom E) (ruledParameters (X : Fin 13 → Poly ℤ 13) j))=
      ruledParameters (φ ∘ z) j := by simpa [θ,Function.comp_def] using ruledParameters_map θ (X : Fin 13 → Poly ℤ 13) j
  rw [eval_rename,show Fin.append (φ ∘ z) Fin.elim0 ∘ Fin.castAdd 0=φ ∘ z from funext (Fin.append_left _ _),ev,←ruledParameters_map]
  change φ (ruledParameters z j)=φ (Fin.append (Fin.append p (squareCentreFrequency p μ δ)) w j)
  simp only [ruledParameters,head,tail,hp,hm,squareCentreFrequency]
  rfl

/-- The original trace is O(q) off a uniformly bounded codimension-six
locus when the residual cubic vanishes and δ is nonzero. -/
theorem fiveTernary_nonproportional_geometric_bound {k : Type} [Field k] [Fintype k] [NeZero (2:k)]
    (H : NormalForms k 3 5) (M : NormalForms (Alg k) 3 5) (defined : ∀ i,M.outputs i=geometric (H.outputs i))
    (model : ∀ x,H.mapValue x=ternarySquareCentreMap x) (res : ∀ x,eval x H.residual=0)
    (p : Vec k 3) (P : p 0≠0 ∨ p 1≠0) (μ δ : k) (nd : δ≠0) (c : Vec k 5) (l : Vec k 3)
    (ψ : AddChar k ℂ) (nt : ψ≠1) :
    let y := Fin.append p (squareCentreFrequency p μ δ)
    let w := Fin.append c l
    (∀ i,¬geomGrid (squareNonproportionalSupport (Alg k) i) (Fin.append y w)) →
      ‖twoEndpointTrace H M ψ y w‖≤8*residueSize k := by
  intro y w off
  obtain ⟨i,nz⟩ : ∃ i : Fin 2,p i.castSucc≠0 := P.elim (fun h ↦ ⟨0,h⟩) (fun h ↦ ⟨1,h⟩)
  exact (fiveTernary_squareCentre_trace_bounds H M defined model 0 (by simpa using res) p P μ δ nd c l ψ nt).1 rfl
    (fun zero ↦ off i (ruledSupport_mem (algebraMap k (Alg k)) i p μ δ w nz zero))

end DimensionGrowth
