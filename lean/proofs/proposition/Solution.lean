import Mathlib
import Target


lemma induce_edgeSet_ncard_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    2 * (G.induce (↑S : Set (Fin n))).edgeSet.ncard =
      ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card := by
  classical
  have hfin : (G.induce (↑S : Set (Fin n))).edgeSet.Finite := Set.toFinite _
  rw [Set.ncard_eq_toFinset_card _ hfin]
  let E := hfin.toFinset
  let P := (S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)
  have hsum : ∑ e ∈ E, (P.filter (fun p : Fin n × Fin n =>
      ∃ (h1 : p.1 ∈ S) (h2 : p.2 ∈ S), s(⟨p.1, h1⟩, ⟨p.2, h2⟩) = e)).card = P.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨u, v⟩
      simp only [Finset.mem_biUnion, Finset.mem_filter, E, P, Set.Finite.mem_toFinset,
        Finset.mem_product]
      constructor
      · rintro ⟨_, _, hp, _⟩; exact hp
      · rintro ⟨⟨hu, hv⟩, hadj⟩
        exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hadj, ⟨⟨hu, hv⟩, hadj⟩, hu, hv, rfl⟩
    · intro e1 _ e2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter] at hp1 hp2
      rcases hp1.2 with ⟨h1, h2, rfl⟩
      rcases hp2.2 with ⟨h1', h2', heq⟩
      exact hne heq
  rw [← hsum]
  have h2 : ∀ e ∈ E, (P.filter (fun p : Fin n × Fin n =>
      ∃ (h1 : p.1 ∈ S) (h2 : p.2 ∈ S), s(⟨p.1, h1⟩, ⟨p.2, h2⟩) = e)).card = 2 := by
    intro e he
    simp only [E, Set.Finite.mem_toFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a.1 b.1 := he
      have hne : a.1 ≠ b.1 := G.ne_of_adj hab
      have hset : P.filter (fun p : Fin n × Fin n =>
          ∃ (h1 : p.1 ∈ S) (h2 : p.2 ∈ S), s(⟨p.1, h1⟩, ⟨p.2, h2⟩) = s(a, b)) =
          {(a.1, b.1), (b.1, a.1)} := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, P, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk]
        constructor
        · rintro ⟨⟨⟨hu, hv⟩, _⟩, _, _, h⟩
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; exact ⟨rfl, rfl⟩
          · right; exact ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨a.2, b.2⟩, hab⟩, a.2, b.2, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨⟨b.2, a.2⟩, hab.symm⟩, b.2, a.2, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair]
      intro h
      exact hne (congrArg Prod.fst h)
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

lemma neighborSet_ncard_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    (G.neighborSet u).ncard = (Finset.univ.filter (fun v => G.Adj u v)).card := by
  classical
  have hfin : (G.neighborSet u).Finite := Set.toFinite _
  rw [Set.ncard_eq_toFinset_card _ hfin]
  congr 1
  ext v
  simp [SimpleGraph.mem_neighborSet]

lemma hasSparseHalf_of_ordered {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n))
    (hcard : S.card = n / 2)
    (he : 25 * ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤ n ^ 2) :
    HasSparseHalf G := by
  refine ⟨S, hcard, ?_⟩
  have h := induce_edgeSet_ncard_eq G S
  omega

lemma choose_mul_eq (a b : ℕ) : (a + 1) * Nat.choose a b = (b + 1) * Nat.choose (a + 1) (b + 1) := by
  have h := Nat.add_one_mul_choose_eq a b
  linarith

lemma exists_subset_ordered_edges_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Finset (Fin n)) (m : ℕ) (hm : m ≤ C.card) :
    ∃ S : Finset (Fin n), S ⊆ C ∧ S.card = m ∧
      C.card * (C.card - 1) * ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤
        m * (m - 1) * ((C ×ˢ C).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card := by
  by_cases hm2 : m ≤ 1
  · obtain ⟨S, hSC, hcard⟩ := Finset.exists_subset_card_eq hm
    refine ⟨S, hSC, hcard, ?_⟩
    have h0 : ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨u, v⟩ hp hadj
      rw [Finset.mem_product] at hp
      have hne : u ≠ v := G.ne_of_adj hadj
      have h2 : 2 ≤ S.card := by
        calc 2 = ({u, v} : Finset (Fin n)).card := (Finset.card_pair hne).symm
          _ ≤ S.card := Finset.card_le_card (Finset.insert_subset hp.1 (Finset.singleton_subset_iff.mpr hp.2))
      omega
    rw [h0, mul_zero]
    exact Nat.zero_le _
  · have hm2' : 2 ≤ m := by omega
    let P := (C ×ˢ C).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)
    let F := C.powersetCard m
    have hFne : F.Nonempty := by
      obtain ⟨S, hSC, hcard⟩ := Finset.exists_subset_card_eq hm
      exact ⟨S, Finset.mem_powersetCard.mpr ⟨hSC, hcard⟩⟩
    have hsum : ∑ S ∈ F, ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card =
        Nat.choose (C.card - 2) (m - 2) * P.card := by
      have h1 : ∀ S ∈ F, ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card =
          ∑ p ∈ P, if p.1 ∈ S ∧ p.2 ∈ S then 1 else 0 := by
        intro S hS
        have hSC := (Finset.mem_powersetCard.mp hS).1
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, P, Finset.mem_product]
        constructor
        · rintro ⟨⟨hu, hv⟩, hadj⟩
          exact ⟨⟨⟨hSC hu, hSC hv⟩, hadj⟩, hu, hv⟩
        · rintro ⟨⟨_, hadj⟩, hu, hv⟩
          exact ⟨⟨hu, hv⟩, hadj⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∀ p ∈ P, (∑ S ∈ F, if p.1 ∈ S ∧ p.2 ∈ S then 1 else 0) =
          Nat.choose (C.card - 2) (m - 2) := by
        intro ⟨u, v⟩ hp
        simp only [P, Finset.mem_filter, Finset.mem_product] at hp
        rcases hp with ⟨⟨hu, hv⟩, hadj⟩
        have huv : u ≠ v := G.ne_of_adj hadj
        rw [Finset.sum_boole, Nat.cast_id]
        let C' := (C.erase u).erase v
        have hC'card : C'.card = C.card - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
              Finset.card_erase_of_mem hu]
          omega
        have hbij : (F.filter (fun S => u ∈ S ∧ v ∈ S)).card = (C'.powersetCard (m - 2)).card := by
          apply Finset.card_bij (fun S _ => (S.erase u).erase v)
          · intro S hS
            simp only [Finset.mem_filter, F, Finset.mem_powersetCard] at hS
            rw [Finset.mem_powersetCard]
            refine ⟨?_, ?_⟩
            · intro x hx
              simp only [Finset.mem_erase, C'] at hx ⊢
              exact ⟨hx.1, hx.2.1, hS.1.1 hx.2.2⟩
            · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hS.2.2⟩),
                  Finset.card_erase_of_mem hS.2.1, hS.1.2]
              omega
          · intro S1 hS1 S2 hS2 heq
            simp only [Finset.mem_filter] at hS1 hS2
            ext x
            by_cases hxu : x = u
            · subst hxu; simp [hS1.2.1, hS2.2.1]
            · by_cases hxv : x = v
              · subst hxv; simp [hS1.2.2, hS2.2.2]
              · have hmem := Finset.ext_iff.mp heq x
                simp only [Finset.mem_erase] at hmem
                exact ⟨fun hx => (hmem.mp ⟨hxv, hxu, hx⟩).2.2, fun hx => (hmem.mpr ⟨hxv, hxu, hx⟩).2.2⟩
          · intro T hT
            rw [Finset.mem_powersetCard] at hT
            refine ⟨insert u (insert v T), ?_, ?_⟩
            · simp only [Finset.mem_filter, F, Finset.mem_powersetCard]
              have huT : u ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 h)).2).1 rfl
              have hvT : v ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
              refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self _ _,
                Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
              · intro x hx
                simp only [Finset.mem_insert] at hx
                rcases hx with rfl | rfl | hx
                · exact hu
                · exact hv
                · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 hx)).2).2
              · rw [Finset.card_insert_of_notMem (by simp [huv, huT]),
                    Finset.card_insert_of_notMem hvT, hT.2]
                omega
            · have huT : u ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 h)).2).1 rfl
              have hvT : v ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
              rw [Finset.erase_insert (by simp [huv, huT]), Finset.erase_insert hvT]
        rw [hbij, Finset.card_powersetCard, hC'card]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    obtain ⟨S, hSF, hmin⟩ := Finset.exists_min_image F
      (fun S => ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card) hFne
    have hle : F.card * ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤
        Nat.choose (C.card - 2) (m - 2) * P.card := by
      rw [← hsum]
      calc F.card * ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card
          = ∑ _ ∈ F, ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card := by
              rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ T ∈ F, ((T ×ˢ T).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card :=
              Finset.sum_le_sum (fun T hT => hmin T hT)
    have hFcard : F.card = Nat.choose C.card m := Finset.card_powersetCard m C
    rw [hFcard] at hle
    have hchoose_pos : 0 < Nat.choose C.card m := Nat.choose_pos hm
    have hid : C.card * (C.card - 1) * Nat.choose (C.card - 2) (m - 2) =
        m * (m - 1) * Nat.choose C.card m := by
      have h1 := choose_mul_eq (C.card - 1) (m - 1)
      have h2 := choose_mul_eq (C.card - 2) (m - 2)
      have hc1 : C.card - 1 + 1 = C.card := by omega
      have hc2 : C.card - 2 + 1 = C.card - 1 := by omega
      have hm1 : m - 1 + 1 = m := by omega
      have hm2'' : m - 2 + 1 = m - 1 := by omega
      rw [hc1, hm1] at h1
      rw [hc2, hm2''] at h2
      calc C.card * (C.card - 1) * Nat.choose (C.card - 2) (m - 2)
          = C.card * ((C.card - 1) * Nat.choose (C.card - 2) (m - 2)) := by ring
        _ = C.card * ((m - 1) * Nat.choose (C.card - 1) (m - 1)) := by rw [h2]
        _ = (C.card * Nat.choose (C.card - 1) (m - 1)) * (m - 1) := by ring
        _ = (m * Nat.choose C.card m) * (m - 1) := by rw [h1]
        _ = m * (m - 1) * Nat.choose C.card m := by ring
    refine ⟨S, (Finset.mem_powersetCard.mp hSF).1, (Finset.mem_powersetCard.mp hSF).2, ?_⟩
    have hmul : Nat.choose C.card m *
        (C.card * (C.card - 1) * ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card) ≤
        Nat.choose C.card m * (m * (m - 1) * P.card) := by
      calc Nat.choose C.card m *
            (C.card * (C.card - 1) * ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card)
          = C.card * (C.card - 1) * (Nat.choose C.card m *
              ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card) := by ring
        _ ≤ C.card * (C.card - 1) * (Nat.choose (C.card - 2) (m - 2) * P.card) :=
              Nat.mul_le_mul_left _ hle
        _ = (C.card * (C.card - 1) * Nat.choose (C.card - 2) (m - 2)) * P.card := by ring
        _ = (m * (m - 1) * Nat.choose C.card m) * P.card := by rw [hid]
        _ = Nat.choose C.card m * (m * (m - 1) * P.card) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hchoose_pos

-- =====================================================================
-- Part 2: Cyclic position and Andrasfai sparse-subset lemmas
-- =====================================================================

def vegaBorderPos {i : ℕ} : VegaVertex i → ℕ
  | .red j => j.val
  | .blue k => i + k.val
  | .green l => 2 * i + l.val
  | _ => 0

def isBorder {i : ℕ} : VegaVertex i → Prop
  | .red _ | .blue _ | .green _ => True
  | _ => False

def cdist (L x y : ℕ) : ℕ := if x ≤ y then y - x else y + L - x

lemma vegaBorderPos_lt {i : ℕ} (hi : 2 ≤ i) (v : VegaVertex i) (hb : isBorder v) :
    vegaBorderPos v < 3 * i - 1 := by
  cases v with
  | red j => simp only [vegaBorderPos]; omega
  | blue k => simp only [vegaBorderPos]; omega
  | green l => simp only [vegaBorderPos]; omega
  | cycleX _ => exact False.elim hb
  | cycleY _ => exact False.elim hb
  | apexX => exact False.elim hb
  | apexY => exact False.elim hb

lemma vegaBorder_adj_iff {n i : ℕ} (hi : 2 ≤ i) {G : SimpleGraph (Fin n)}
    {dY dR : Bool} {f : Fin n → VegaVertex i} (hV : VegaBlowup G dY dR f)
    {u v : Fin n} (hu : isBorder (f u)) (hv : isBorder (f v)) :
    G.Adj u v ↔
      i ≤ cdist (3 * i - 1) (vegaBorderPos (f u)) (vegaBorderPos (f v)) ∧
      cdist (3 * i - 1) (vegaBorderPos (f u)) (vegaBorderPos (f v)) ≤ 2 * i - 1 := by
  rw [hV.2.2 u v]
  simp only [VegaAdj, hV.1 u, hV.1 v, true_and, cdist]
  generalize hfu : f u = a
  generalize hfv : f v = b
  rw [hfu] at hu; rw [hfv] at hv
  cases a with
  | red j =>
    cases b with
    | red j2 =>
      have := j.isLt; have := j2.isLt
      simp only [VegaForward, or_self, vegaBorderPos, false_iff, not_and, not_le]
      by_cases h : j.val ≤ j2.val <;> simp only [h, ↓reduceIte] <;> omega
    | blue k =>
      have := j.isLt; have := k.isLt
      simp only [VegaForward, or_false, vegaBorderPos]
      by_cases h : j.val ≤ i + k.val <;> simp only [h, ↓reduceIte] <;> omega
    | green l =>
      have := j.isLt; have := l.isLt
      simp only [VegaForward, false_or, vegaBorderPos]
      by_cases h : j.val ≤ 2 * i + l.val <;> simp only [h, ↓reduceIte] <;> omega
    | cycleX _ => exact False.elim hv
    | cycleY _ => exact False.elim hv
    | apexX => exact False.elim hv
    | apexY => exact False.elim hv
  | blue k =>
    cases b with
    | red j =>
      have := j.isLt; have := k.isLt
      simp only [VegaForward, false_or, vegaBorderPos]
      by_cases h : i + k.val ≤ j.val <;> simp only [h, ↓reduceIte] <;> omega
    | blue k2 =>
      have := k.isLt; have := k2.isLt
      simp only [VegaForward, or_self, vegaBorderPos, false_iff, not_and, not_le]
      by_cases h : i + k.val ≤ i + k2.val <;> simp only [h, ↓reduceIte] <;> omega
    | green l =>
      have := k.isLt; have := l.isLt
      simp only [VegaForward, or_false, vegaBorderPos]
      by_cases h : i + k.val ≤ 2 * i + l.val <;> simp only [h, ↓reduceIte] <;> omega
    | cycleX _ => exact False.elim hv
    | cycleY _ => exact False.elim hv
    | apexX => exact False.elim hv
    | apexY => exact False.elim hv
  | green l =>
    cases b with
    | red j =>
      have := j.isLt; have := l.isLt
      simp only [VegaForward, or_false, vegaBorderPos]
      by_cases h : 2 * i + l.val ≤ j.val <;> simp only [h, ↓reduceIte] <;> omega
    | blue k =>
      have := k.isLt; have := l.isLt
      simp only [VegaForward, false_or, vegaBorderPos]
      by_cases h : 2 * i + l.val ≤ i + k.val <;> simp only [h, ↓reduceIte] <;> omega
    | green l2 =>
      have := l.isLt; have := l2.isLt
      simp only [VegaForward, or_self, vegaBorderPos, false_iff, not_and, not_le]
      by_cases h : 2 * i + l.val ≤ 2 * i + l2.val <;> simp only [h, ↓reduceIte] <;> omega
    | cycleX _ => exact False.elim hv
    | cycleY _ => exact False.elim hv
    | apexX => exact False.elim hv
    | apexY => exact False.elim hv
  | cycleX _ => exact False.elim hu
  | cycleY _ => exact False.elim hu
  | apexX => exact False.elim hu
  | apexY => exact False.elim hu

-- General Q+ / Q- lemma on any 2m-vertex subset W of VΓ:
-- Given a maximizing independent arc Ia of size t < m,
-- there exists Q ⊆ W of size m with ordered_edges Q ≤ t * (m - t).
lemma andrasfai_Qpm {n i : ℕ} (hi : 2 ≤ i) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {dY dR : Bool} {f : Fin n → VegaVertex i} (hV : VegaBlowup G dY dR f)
    (W : Finset (Fin n)) (m : ℕ) (hWcard : W.card = 2 * m)
    (hWb : ∀ u ∈ W, isBorder (f u))
    (a : ℕ) (ha : a < 3 * i - 1)
    (hmax : ∀ b < 3 * i - 1,
      (W.filter (fun u => cdist (3 * i - 1) b (vegaBorderPos (f u)) < i)).card ≤
      (W.filter (fun u => cdist (3 * i - 1) a (vegaBorderPos (f u)) < i)).card) :
    let t := (W.filter (fun u => cdist (3 * i - 1) a (vegaBorderPos (f u)) < i)).card
    ∃ Q : Finset (Fin n), Q ⊆ W ∧ Q.card = m ∧
      ((Q ×ˢ Q).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤ t * (m - t) := by
  intro t
  set L := 3 * i - 1 with hLdef
  let p' : Fin n → ℕ := fun u => cdist L a (vegaBorderPos (f u))
  have hp'_lt : ∀ u ∈ W, p' u < L := fun u hu => by have := vegaBorderPos_lt hi (f u) (hWb u hu); simp only [p', cdist]; split_ifs <;> omega
  have hadj_p' : ∀ u ∈ W, ∀ v ∈ W,
      G.Adj u v ↔ i ≤ cdist L (p' u) (p' v) ∧ cdist L (p' u) (p' v) ≤ 2 * i - 1 := by
    intro u hu v hv
    rw [vegaBorder_adj_iff hi hV (hWb u hu) (hWb v hv)]
    have hcd : cdist L (p' u) (p' v) = cdist L (vegaBorderPos (f u)) (vegaBorderPos (f v)) := by
      simp only [cdist, p']
      have hu' := vegaBorderPos_lt hi (f u) (hWb u hu)
      have hv' := vegaBorderPos_lt hi (f v) (hWb v hv)
      split_ifs <;> omega
    rw [hcd]
  let Ia := W.filter (fun u => p' u < i)
  have hIa_card : Ia.card = t := rfl
  have hIa_indep : ∀ u ∈ Ia, ∀ v ∈ Ia, ¬ G.Adj u v := by
    intro u hu v hv hadj
    rw [Finset.mem_filter] at hu hv
    rw [hadj_p' u hu.1 v hv.1] at hadj
    simp only [cdist] at hadj
    split_ifs at hadj <;> omega
  by_cases htm : m ≤ t
  · obtain ⟨Q, hQIa, hQcard⟩ := Finset.exists_subset_card_eq (hIa_card.symm ▸ htm)
    refine ⟨Q, hQIa.trans (Finset.filter_subset _ _), hQcard, ?_⟩
    have h0 : ((Q ×ˢ Q).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨u, v⟩ hp hadj
      rw [Finset.mem_product] at hp
      exact hIa_indep u (hQIa hp.1) v (hQIa hp.2) hadj
    rw [h0]; exact Nat.zero_le _
  · have htlt : t < m := by omega
    let d := m - t
    have hd_pos : 0 < d := by omega
    let Wrest := W \ Ia
    have hWrest_card : Wrest.card = 2 * d + t := by
      have hsub : Ia ⊆ W := Finset.filter_subset _ _
      rw [Finset.card_sdiff_of_subset hsub, hWcard, hIa_card]
      omega
    -- Sort Wrest by p'
    let lst := Wrest.toList.mergeSort (fun u v => decide (p' u ≤ p' v))
    have hperm : lst.Perm Wrest.toList := List.mergeSort_perm _ _
    have hnodup : lst.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList Wrest)
    have hlen : lst.length = 2 * d + t := by
      rw [hperm.length_eq, Finset.length_toList, hWrest_card]
    have hmem_lst : ∀ x, x ∈ lst ↔ x ∈ Wrest := fun x => by
      rw [hperm.mem_iff, Finset.mem_toList]
    have hsorted : lst.Pairwise (fun u v => p' u ≤ p' v) := by
      have hpw := List.pairwise_mergeSort (le := fun u v => decide (p' u ≤ p' v))
        (by intro a b c hab hbc; exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
        (by intro a b; rcases le_total (p' a) (p' b) with h | h <;> simp [h])
        Wrest.toList
      exact hpw.imp (fun h => of_decide_eq_true h)
    let get : Fin (2 * d + t) → Fin n := fun k => lst[k.val]'(by omega)
    have hget_inj : Function.Injective get := by
      intro a b hab
      ext
      exact (List.Nodup.getElem_inj_iff hnodup).mp hab
    have hget_mem : ∀ k, get k ∈ Wrest := fun k => (hmem_lst _).mp (List.getElem_mem _)
    have hget_W : ∀ k, get k ∈ W := fun k => (Finset.mem_sdiff.mp (hget_mem k)).1
    have hget_ge_i : ∀ k, i ≤ p' (get k) := by
      intro k
      have hnot := (Finset.mem_sdiff.mp (hget_mem k)).2
      simp only [Ia, Finset.mem_filter, not_and, not_lt] at hnot
      exact hnot (hget_W k)
    have hget_mono : ∀ a b : Fin (2 * d + t), a.val ≤ b.val → p' (get a) ≤ p' (get b) := by
      intro a b hab
      rcases eq_or_lt_of_le hab with heq | hlt
      · have : a = b := Fin.ext heq; rw [this]
      · exact (List.pairwise_iff_getElem.mp hsorted) a.val b.val (by omega) (by omega) hlt
    let R : Finset (Fin n) := Finset.univ.image (fun j : Fin d => get ⟨j.val, by omega⟩)
    let M : Finset (Fin n) := Finset.univ.image (fun j : Fin t => get ⟨d + j.val, by omega⟩)
    let Lset : Finset (Fin n) := Finset.univ.image (fun j : Fin d => get ⟨d + t + j.val, by omega⟩)
    have hR_card : R.card = d := by
      rw [Finset.card_image_of_injective _ (fun a b h => by
        have := hget_inj h; exact Fin.ext (by simpa using congrArg Fin.val this)), Finset.card_fin]
    have hM_card : M.card = t := by
      rw [Finset.card_image_of_injective _ (fun a b h => by
        have := hget_inj h; exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)), Finset.card_fin]
    have hL_card : Lset.card = d := by
      rw [Finset.card_image_of_injective _ (fun a b h => by
        have := hget_inj h; exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)), Finset.card_fin]
    have hR_sub : R ⊆ Wrest := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact hget_mem _
    have hM_sub : M ⊆ Wrest := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact hget_mem _
    have hL_sub : Lset ⊆ Wrest := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact hget_mem _
    have hRM_disj : Disjoint R M := by
      rw [Finset.disjoint_left]; intro x hxR hxM
      rcases Finset.mem_image.mp hxR with ⟨j1, _, rfl⟩
      rcases Finset.mem_image.mp hxM with ⟨j2, _, heq⟩
      have := congrArg Fin.val (hget_inj heq); dsimp at this; omega
    have hML_disj : Disjoint M Lset := by
      rw [Finset.disjoint_left]; intro x hxM hxL
      rcases Finset.mem_image.mp hxM with ⟨j1, _, rfl⟩
      rcases Finset.mem_image.mp hxL with ⟨j2, _, heq⟩
      have := congrArg Fin.val (hget_inj heq); dsimp at this; omega
    have hRL_disj : Disjoint R Lset := by
      rw [Finset.disjoint_left]; intro x hxR hxL
      rcases Finset.mem_image.mp hxR with ⟨j1, _, rfl⟩
      rcases Finset.mem_image.mp hxL with ⟨j2, _, heq⟩
      have := congrArg Fin.val (hget_inj heq); dsimp at this; omega
    let vStar := get ⟨d - 1, by omega⟩
    let wStar := get ⟨d + t, by omega⟩
    -- Check 1: if p' vStar >= 2*i, then M ∪ Lset is independent of size m
    by_cases hvStar : 2 * i ≤ p' vStar
    · refine ⟨M ∪ Lset, Finset.union_subset (hM_sub.trans Finset.sdiff_subset) (hL_sub.trans Finset.sdiff_subset),
        by rw [Finset.card_union_of_disjoint hML_disj, hM_card, hL_card]; omega, ?_⟩
      have h0 : (((M ∪ Lset) ×ˢ (M ∪ Lset)).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ⟨u, v⟩ hp hadj
        rw [Finset.mem_product] at hp
        have hpu : 2 * i ≤ p' u ∧ p' u < L := by
          rcases Finset.mem_union.mp hp.1 with hu | hu
          · rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
            exact ⟨le_trans hvStar (hget_mono _ _ (by dsimp; omega)), hp'_lt _ (hget_W _)⟩
          · rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
            exact ⟨le_trans hvStar (hget_mono _ _ (by dsimp; omega)), hp'_lt _ (hget_W _)⟩
        have hpv : 2 * i ≤ p' v ∧ p' v < L := by
          rcases Finset.mem_union.mp hp.2 with hv | hv
          · rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
            exact ⟨le_trans hvStar (hget_mono _ _ (by dsimp; omega)), hp'_lt _ (hget_W _)⟩
          · rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
            exact ⟨le_trans hvStar (hget_mono _ _ (by dsimp; omega)), hp'_lt _ (hget_W _)⟩
        have huW : u ∈ W := (Finset.union_subset (hM_sub.trans Finset.sdiff_subset) (hL_sub.trans Finset.sdiff_subset)) hp.1
        have hvW : v ∈ W := (Finset.union_subset (hM_sub.trans Finset.sdiff_subset) (hL_sub.trans Finset.sdiff_subset)) hp.2
        rw [hadj_p' u huW v hvW] at hadj
        simp only [cdist] at hadj
        split_ifs at hadj <;> omega
      rw [h0]; exact Nat.zero_le _
    -- Check 2: if p' wStar <= 2*i - 2, then R ∪ M is independent of size m
    · by_cases hwStar : p' wStar ≤ 2 * i - 2
      · refine ⟨R ∪ M, Finset.union_subset (hR_sub.trans Finset.sdiff_subset) (hM_sub.trans Finset.sdiff_subset),
          by rw [Finset.card_union_of_disjoint hRM_disj, hR_card, hM_card]; omega, ?_⟩
        have h0 : (((R ∪ M) ×ˢ (R ∪ M)).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ⟨u, v⟩ hp hadj
          rw [Finset.mem_product] at hp
          have hpu : i ≤ p' u ∧ p' u ≤ 2 * i - 2 := by
            rcases Finset.mem_union.mp hp.1 with hu | hu
            · rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
              exact ⟨hget_ge_i _, le_trans (hget_mono _ _ (by dsimp; omega)) hwStar⟩
            · rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
              exact ⟨hget_ge_i _, le_trans (hget_mono _ _ (by dsimp; omega)) hwStar⟩
          have hpv : i ≤ p' v ∧ p' v ≤ 2 * i - 2 := by
            rcases Finset.mem_union.mp hp.2 with hv | hv
            · rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
              exact ⟨hget_ge_i _, le_trans (hget_mono _ _ (by dsimp; omega)) hwStar⟩
            · rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
              exact ⟨hget_ge_i _, le_trans (hget_mono _ _ (by dsimp; omega)) hwStar⟩
          have huW : u ∈ W := (Finset.union_subset (hR_sub.trans Finset.sdiff_subset) (hM_sub.trans Finset.sdiff_subset)) hp.1
          have hvW : v ∈ W := (Finset.union_subset (hR_sub.trans Finset.sdiff_subset) (hM_sub.trans Finset.sdiff_subset)) hp.2
          rw [hadj_p' u huW v hvW] at hadj
          simp only [cdist] at hadj
          split_ifs at hadj <;> omega
        rw [h0]; exact Nat.zero_le _
      -- Main case: R ⊆ [i, 2i-1] and Lset ⊆ [2i-1, 3i-2]
      · have hvStar_le : p' vStar ≤ 2 * i - 1 := by omega
        have hwStar_ge : 2 * i - 1 ≤ p' wStar := by omega
        -- Prove p' wStar - p' vStar >= i by maximality of t
        have hgap : i ≤ p' wStar - p' vStar := by
          by_contra hlt
          push Not at hlt
          let b := if a + p' vStar < L then a + p' vStar else a + p' vStar - L
          have hb_lt : b < L := by dsimp only [b]; have := hp'_lt vStar (hget_W _); split_ifs <;> omega
          let Ib := W.filter (fun u => cdist L b (vegaBorderPos (f u)) < i)
          have hsub : insert vStar (insert wStar M) ⊆ Ib := by
            intro z hz
            have hzw : z ∈ W ∧ p' vStar ≤ p' z ∧ p' z ≤ p' wStar := by
              simp only [Finset.mem_insert] at hz
              rcases hz with rfl | rfl | hzM
              · exact ⟨hget_W _, le_refl _, hget_mono _ _ (by dsimp; omega)⟩
              · exact ⟨hget_W _, hget_mono _ _ (by dsimp; omega), le_refl _⟩
              · rcases Finset.mem_image.mp hzM with ⟨j, _, rfl⟩
                exact ⟨hget_W _, hget_mono _ _ (by dsimp; omega), hget_mono _ _ (by dsimp; omega)⟩
            rw [Finset.mem_filter]
            refine ⟨hzw.1, ?_⟩
            have hcd : cdist L b (vegaBorderPos (f z)) = p' z - p' vStar := by
              have hz_lt := vegaBorderPos_lt hi (f z) (hWb z hzw.1)
              have hv_lt := vegaBorderPos_lt hi (f vStar) (hWb vStar (hget_W _))
              simp only [cdist, b, p'] at *
              split_ifs at * <;> omega
            omega
          have hvM : vStar ∉ M := fun h => Finset.disjoint_left.mp hRM_disj
            (Finset.mem_image.mpr ⟨⟨d - 1, by omega⟩, Finset.mem_univ _, rfl⟩) h
          have hwM : wStar ∉ M := fun h => Finset.disjoint_left.mp hML_disj h
            (Finset.mem_image.mpr ⟨⟨0, hd_pos⟩, Finset.mem_univ _, by simp [wStar]⟩)
          have hvw : vStar ≠ wStar := fun h => by
            have := congrArg Fin.val (hget_inj h); dsimp at this; omega
          have hcard_ge : t + 2 ≤ Ib.card := by
            calc t + 2 = (insert vStar (insert wStar M)).card := by
                  rw [Finset.card_insert_of_notMem (by simp [hvw, hvM]),
                      Finset.card_insert_of_notMem hwM, hM_card]
              _ ≤ Ib.card := Finset.card_le_card hsub
          have hle : Ib.card ≤ t := hmax b hb_lt
          omega
        -- Now define Q+ = Ia ∪ R and Q- = Ia ∪ Lset
        let Qp := Ia ∪ R
        let Qm := Ia ∪ Lset
        have hIaR_disj : Disjoint Ia R := Disjoint.mono_right hR_sub disjoint_sdiff_self_right
        have hIaL_disj : Disjoint Ia Lset := Disjoint.mono_right hL_sub disjoint_sdiff_self_right
        have hQp_card : Qp.card = m := by
          rw [Finset.card_union_of_disjoint hIaR_disj, hIa_card, hR_card]; omega
        have hQm_card : Qm.card = m := by
          rw [Finset.card_union_of_disjoint hIaL_disj, hIa_card, hL_card]; omega
        -- R is independent, Lset is independent
        have hR_indep : ∀ u ∈ R, ∀ v ∈ R, ¬ G.Adj u v := by
          intro u hu v hv hadj
          rcases Finset.mem_image.mp hu with ⟨j1, _, rfl⟩
          rcases Finset.mem_image.mp hv with ⟨j2, _, rfl⟩
          have h1 := hget_ge_i ⟨j1.val, by omega⟩
          have h2 : p' (get ⟨j1.val, by omega⟩) ≤ 2 * i - 1 := le_trans (hget_mono _ _ (by dsimp; omega)) hvStar_le
          have h3 := hget_ge_i ⟨j2.val, by omega⟩
          have h4 : p' (get ⟨j2.val, by omega⟩) ≤ 2 * i - 1 := le_trans (hget_mono _ _ (by dsimp; omega)) hvStar_le
          rw [hadj_p' _ (hget_W _) _ (hget_W _)] at hadj
          simp only [cdist] at hadj; split_ifs at hadj <;> omega
        have hL_indep : ∀ u ∈ Lset, ∀ v ∈ Lset, ¬ G.Adj u v := by
          intro u hu v hv hadj
          rcases Finset.mem_image.mp hu with ⟨j1, _, rfl⟩
          rcases Finset.mem_image.mp hv with ⟨j2, _, rfl⟩
          have h1 : 2 * i - 1 ≤ p' (get ⟨d + t + j1.val, by omega⟩) := le_trans hwStar_ge (hget_mono _ _ (by dsimp; omega))
          have h2 := hp'_lt _ (hget_W ⟨d + t + j1.val, by omega⟩)
          have h3 : 2 * i - 1 ≤ p' (get ⟨d + t + j2.val, by omega⟩) := le_trans hwStar_ge (hget_mono _ _ (by dsimp; omega))
          have h4 := hp'_lt _ (hget_W ⟨d + t + j2.val, by omega⟩)
          rw [hadj_p' _ (hget_W _) _ (hget_W _)] at hadj
          simp only [cdist] at hadj; split_ifs at hadj <;> omega
        -- No u ∈ Ia can be adjacent to both some v ∈ R and some w ∈ Lset
        have hno_both : ∀ u ∈ Ia, ∀ v ∈ R, ∀ w ∈ Lset, ¬ (G.Adj u v ∧ G.Adj u w) := by
          intro u hu v hv w hw ⟨huv, huw⟩
          rw [Finset.mem_filter] at hu
          rcases Finset.mem_image.mp hv with ⟨j1, _, rfl⟩
          rcases Finset.mem_image.mp hw with ⟨j2, _, rfl⟩
          have hv_le : p' (get ⟨j1.val, by omega⟩) ≤ p' vStar := hget_mono _ _ (by dsimp; omega)
          have hw_ge : p' wStar ≤ p' (get ⟨d + t + j2.val, by omega⟩) := hget_mono _ _ (by dsimp; omega)
          have hv_ge := hget_ge_i ⟨j1.val, by omega⟩
          have hw_lt := hp'_lt _ (hget_W ⟨d + t + j2.val, by omega⟩)
          rw [hadj_p' u hu.1 _ (hget_W _)] at huv huw
          simp only [cdist] at huv huw
          split_ifs at huv huw <;> omega
        -- Bound ordered edges of Qp and Qm:
        -- ord(Qp) = 2 * |(Ia × R).filter adj|, ord(Qm) = 2 * |(Ia × Lset).filter adj|
        classical
        let IaR := Ia.filter (fun u => ∃ v ∈ R, G.Adj u v)
        let IaL := Ia.filter (fun u => ∃ w ∈ Lset, G.Adj u w)
        have hIaRL_disj : Disjoint IaR IaL := by
          rw [Finset.disjoint_left]; intro u h1 h2
          rw [Finset.mem_filter] at h1 h2
          rcases h1.2 with ⟨v, hv, huv⟩
          rcases h2.2 with ⟨w, hw, huw⟩
          exact hno_both u h1.1 v hv w hw ⟨huv, huw⟩
        have hsum_Ia : IaR.card + IaL.card ≤ t := by
          rw [← Finset.card_union_of_disjoint hIaRL_disj, ← hIa_card]
          exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        have hQp_ord : ((Qp ×ˢ Qp).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤ 2 * (IaR.card * d) := by
          have hsub : (Qp ×ˢ Qp).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2) ⊆
              (IaR ×ˢ R) ∪ (R ×ˢ IaR) := by
            intro ⟨u, v⟩ hp
            simp only [Finset.mem_filter, Finset.mem_product, Qp, Finset.mem_union] at hp
            rcases hp with ⟨⟨hu | hu, hv | hv⟩, hadj⟩
            · exact False.elim (hIa_indep u hu v hv hadj)
            · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hu, v, hv, hadj⟩, hv⟩)
            · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hu, Finset.mem_filter.mpr ⟨hv, u, hu, hadj.symm⟩⟩)
            · exact False.elim (hR_indep u hu v hv hadj)
          calc ((Qp ×ˢ Qp).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card
              ≤ ((IaR ×ˢ R) ∪ (R ×ˢ IaR)).card := Finset.card_le_card hsub
            _ ≤ (IaR ×ˢ R).card + (R ×ˢ IaR).card := Finset.card_union_le _ _
            _ = 2 * (IaR.card * d) := by rw [Finset.card_product, Finset.card_product, hR_card]; ring
        have hQm_ord : ((Qm ×ˢ Qm).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤ 2 * (IaL.card * d) := by
          have hsub : (Qm ×ˢ Qm).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2) ⊆
              (IaL ×ˢ Lset) ∪ (Lset ×ˢ IaL) := by
            intro ⟨u, v⟩ hp
            simp only [Finset.mem_filter, Finset.mem_product, Qm, Finset.mem_union] at hp
            rcases hp with ⟨⟨hu | hu, hv | hv⟩, hadj⟩
            · exact False.elim (hIa_indep u hu v hv hadj)
            · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hu, v, hv, hadj⟩, hv⟩)
            · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hu, Finset.mem_filter.mpr ⟨hv, u, hu, hadj.symm⟩⟩)
            · exact False.elim (hL_indep u hu v hv hadj)
          calc ((Qm ×ˢ Qm).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card
              ≤ ((IaL ×ˢ Lset) ∪ (Lset ×ˢ IaL)).card := Finset.card_le_card hsub
            _ ≤ (IaL ×ˢ Lset).card + (Lset ×ˢ IaL).card := Finset.card_union_le _ _
            _ = 2 * (IaL.card * d) := by rw [Finset.card_product, Finset.card_product, hL_card]; ring
        by_cases hle : IaR.card ≤ IaL.card
        · refine ⟨Qp, Finset.union_subset (Finset.filter_subset _ _) (hR_sub.trans Finset.sdiff_subset), hQp_card, ?_⟩
          have h2 : 2 * IaR.card ≤ t := by omega
          calc ((Qp ×ˢ Qp).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card
              ≤ 2 * (IaR.card * d) := hQp_ord
            _ = (2 * IaR.card) * d := by ring
            _ ≤ t * d := Nat.mul_le_mul_right d h2
        · refine ⟨Qm, Finset.union_subset (Finset.filter_subset _ _) (hL_sub.trans Finset.sdiff_subset), hQm_card, ?_⟩
          have h2 : 2 * IaL.card ≤ t := by omega
          calc ((Qm ×ˢ Qm).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card
              ≤ 2 * (IaL.card * d) := hQm_ord
            _ = (2 * IaL.card) * d := by ring
            _ ≤ t * d := Nat.mul_le_mul_right d h2

-- Existence of maximizing independent arc Ia with (3*i - 1) * t >= i * (2*m)
lemma andrasfai_exists_max {n i : ℕ} (hi : 2 ≤ i)
    {f : Fin n → VegaVertex i} (W : Finset (Fin n)) (m : ℕ) (hWcard : W.card = 2 * m)
    (hWb : ∀ u ∈ W, isBorder (f u)) :
    ∃ a < 3 * i - 1,
      (∀ b < 3 * i - 1,
        (W.filter (fun u => cdist (3 * i - 1) b (vegaBorderPos (f u)) < i)).card ≤
        (W.filter (fun u => cdist (3 * i - 1) a (vegaBorderPos (f u)) < i)).card) ∧
      i * (2 * m) ≤ (3 * i - 1) *
        (W.filter (fun u => cdist (3 * i - 1) a (vegaBorderPos (f u)) < i)).card := by
  set L := 3 * i - 1
  have hLpos : 0 < L := by omega
  have hne : (Finset.range L).Nonempty := ⟨0, Finset.mem_range.mpr hLpos⟩
  obtain ⟨a, ha_mem, hmax⟩ := Finset.exists_max_image (Finset.range L)
    (fun b => (W.filter (fun u => cdist L b (vegaBorderPos (f u)) < i)).card) hne
  have ha : a < L := Finset.mem_range.mp ha_mem
  refine ⟨a, ha, fun b hb => hmax b (Finset.mem_range.mpr hb), ?_⟩
  have hsum : ∑ b ∈ Finset.range L,
      (W.filter (fun u => cdist L b (vegaBorderPos (f u)) < i)).card = i * W.card := by
    have h1 : ∀ b ∈ Finset.range L,
        (W.filter (fun u => cdist L b (vegaBorderPos (f u)) < i)).card =
        ∑ u ∈ W, if cdist L b (vegaBorderPos (f u)) < i then 1 else 0 := by
      intro b _; rw [Finset.sum_boole, Nat.cast_id]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ u ∈ W, (∑ b ∈ Finset.range L, if cdist L b (vegaBorderPos (f u)) < i then 1 else 0) = i := by
      intro u hu
      have hpu : vegaBorderPos (f u) < L := vegaBorderPos_lt hi (f u) (hWb u hu)
      rw [Finset.sum_boole, Nat.cast_id]
      have hbij : ((Finset.range L).filter (fun b => cdist L b (vegaBorderPos (f u)) < i)).card =
          (Finset.range i).card := by
        apply Finset.card_bij (fun b _ => cdist L b (vegaBorderPos (f u)))
        · intro b hb; rw [Finset.mem_filter] at hb; exact Finset.mem_range.mpr hb.2
        · intro b1 hb1 b2 hb2 heq
          rw [Finset.mem_filter, Finset.mem_range] at hb1 hb2
          simp only [cdist] at heq
          split_ifs at heq <;> omega
        · intro d hd
          rw [Finset.mem_range] at hd
          let b := if d ≤ vegaBorderPos (f u) then vegaBorderPos (f u) - d else vegaBorderPos (f u) + L - d
          refine ⟨b, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_range]
            dsimp only [b, cdist]
            split_ifs <;> omega
          · dsimp only [b, cdist]
            split_ifs <;> omega
      rw [hbij, Finset.card_range]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hWcard, ← hsum]
  calc ∑ b ∈ Finset.range L, (W.filter (fun u => cdist L b (vegaBorderPos (f u)) < i)).card
      ≤ ∑ _ ∈ Finset.range L, (W.filter (fun u => cdist L a (vegaBorderPos (f u)) < i)).card :=
        Finset.sum_le_sum (fun b hb => hmax b hb)
    _ = L * (W.filter (fun u => cdist L a (vegaBorderPos (f u)) < i)).card := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

-- Sparse subset for i = 3 (L = 8): 1000 * ord(Q) <= 178 * m^2
lemma andrasfai_sparse_i3 {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {dY dR : Bool} {f : Fin n → VegaVertex 3} (hV : VegaBlowup G dY dR f)
    (W : Finset (Fin n)) (m : ℕ) (hWcard : W.card = 2 * m)
    (hWb : ∀ u ∈ W, isBorder (f u)) :
    ∃ Q : Finset (Fin n), Q ⊆ W ∧ Q.card = m ∧
      1000 * ((Q ×ˢ Q).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤ 178 * m ^ 2 := by
  obtain ⟨a, ha, hmax, hge⟩ := andrasfai_exists_max (by omega : 2 ≤ 3) W m hWcard hWb
  set t := (W.filter (fun u => cdist 8 a (vegaBorderPos (f u)) < 3)).card
  by_cases ht77 : 77 * m ≤ 100 * t
  · obtain ⟨Q, hQW, hQcard, hQord⟩ := andrasfai_Qpm (by omega : 2 ≤ 3) hV W m hWcard hWb a ha hmax
    refine ⟨Q, hQW, hQcard, ?_⟩
    by_cases htm : m ≤ t
    · have h0 : ((Q ×ˢ Q).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card = 0 := by
        have : t * (m - t) = 0 := by rw [Nat.sub_eq_zero_of_le htm, mul_zero]
        exact Nat.le_zero.mp (le_trans hQord (le_of_eq this))
      rw [h0]; omega
    · have : 1000 * (t * (m - t)) ≤ 178 * m ^ 2 := by
        zify [show t ≤ m by omega] at ht77 ⊢
        nlinarith
      exact le_trans (Nat.mul_le_mul_left 1000 hQord) this
  · -- 100 * t < 77 * m, and 8 * t >= 6 * m => 4 * t >= 3 * m
    have htlt : 100 * t < 77 * m := by omega
    have h4t : 3 * m ≤ 4 * t := by omega
    let B : ℕ → Finset (Fin n) := fun k => W.filter (fun u => vegaBorderPos (f u) = k % 8)
    let S : ℕ → Finset (Fin n) := fun k => W.filter (fun u => cdist 8 (k % 8) (vegaBorderPos (f u)) < 3)
    have hS_le : ∀ k, (S k).card ≤ t := fun k => hmax (k % 8) (Nat.mod_lt _ (by omega))
    have hSa : (S a).card = t := by
      have : a % 8 = a := Nat.mod_eq_of_lt ha
      simp only [S, this]; rfl
    have hB_disj : ∀ j k, j % 8 ≠ k % 8 → Disjoint (B j) (B k) := by
      intro j k hne; rw [Finset.disjoint_left]; intro u h1 h2
      rw [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
    have hS_eq : ∀ k, S k = B k ∪ B (k + 1) ∪ B (k + 2) := by
      intro k; ext u
      simp only [S, B, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hu, hcd⟩
        have hlt := vegaBorderPos_lt (by omega : 2 ≤ 3) (f u) (hWb u hu)
        simp only [cdist] at hcd
        split_ifs at hcd <;>
        · have : vegaBorderPos (f u) = k % 8 ∨ vegaBorderPos (f u) = (k + 1) % 8 ∨ vegaBorderPos (f u) = (k + 2) % 8 := by omega
          rcases this with h | h | h
          · exact Or.inl (Or.inl ⟨hu, h⟩)
          · exact Or.inl (Or.inr ⟨hu, h⟩)
          · exact Or.inr ⟨hu, h⟩
      · rintro ((⟨hu, h⟩ | ⟨hu, h⟩) | ⟨hu, h⟩) <;>
        · refine ⟨hu, ?_⟩; simp only [cdist, h]; split_ifs <;> omega
    have hS_card : ∀ k, (S k).card = (B k).card + (B (k + 1)).card + (B (k + 2)).card := by
      intro k
      rw [hS_eq k, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
      · exact hB_disj k (k + 1) (by omega)
      · exact Finset.disjoint_union_left.mpr ⟨hB_disj k (k + 2) (by omega), hB_disj (k + 1) (k + 2) (by omega)⟩
    -- Sum of all 8 buckets = 2*m
    have hsum8 : ∀ k, (B k).card + (B (k + 1)).card + (B (k + 2)).card + (B (k + 3)).card +
        (B (k + 4)).card + (B (k + 5)).card + (B (k + 6)).card + (B (k + 7)).card = 2 * m := by
      intro k
      have hU : W = B k ∪ B (k + 1) ∪ B (k + 2) ∪ B (k + 3) ∪ B (k + 4) ∪ B (k + 5) ∪ B (k + 6) ∪ B (k + 7) := by
        ext u; simp only [B, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hu
          have hlt := vegaBorderPos_lt (by omega : 2 ≤ 3) (f u) (hWb u hu)
          have : vegaBorderPos (f u) = k % 8 ∨ vegaBorderPos (f u) = (k + 1) % 8 ∨
                 vegaBorderPos (f u) = (k + 2) % 8 ∨ vegaBorderPos (f u) = (k + 3) % 8 ∨
                 vegaBorderPos (f u) = (k + 4) % 8 ∨ vegaBorderPos (f u) = (k + 5) % 8 ∨
                 vegaBorderPos (f u) = (k + 6) % 8 ∨ vegaBorderPos (f u) = (k + 7) % 8 := by omega
          tauto
        · tauto
      rw [← hWcard, hU]
      repeat rw [Finset.card_union_of_disjoint]
      all_goals
        repeat apply Finset.disjoint_union_left.mpr; constructor
        all_goals exact hB_disj _ _ (by omega)
    -- Every single bucket B k has 100 * (B k).card < 31 * m
    have hB_bound : ∀ k, 100 * (B k).card < 31 * m := by
      intro k
      have h1 := hsum8 k
      have h2 := hS_card k
      have h3 := hS_card (k + 3)
      have h4 := hS_card (k + 6)
      have h5 := hS_le k
      have h6 := hS_le (k + 3)
      have h7 := hS_le (k + 6)
      have heq8 : B (k + 8) = B k := by ext u; simp only [B, Finset.mem_filter, Nat.add_mod_right]
      have h4' : (S (k + 6)).card = (B (k + 6)).card + (B (k + 7)).card + (B k).card := by
        have : k + 6 + 2 = k + 8 := by omega
        have : k + 6 + 1 = k + 7 := by omega
        rw [h4]; simp only [show k + 6 + 1 = k + 7 by omega, show k + 6 + 2 = k + 8 by omega, heq8]
      have h3' : (S (k + 3)).card = (B (k + 3)).card + (B (k + 4)).card + (B (k + 5)).card := by
        exact h3
      omega
    -- Either t + (B (a + 3)).card >= m or t + (B (a + 7)).card >= m
    have hor : m ≤ t + (B (a + 3)).card ∨ m ≤ t + (B (a + 7)).card := by
      by_contra hboth
      push Not at hboth
      have h1 := hsum8 a
      have h2 := hS_card a
      have h3 := hS_card (a + 4)
      have h4 := hS_le (a + 4)
      have h3' : (S (a + 4)).card = (B (a + 4)).card + (B (a + 5)).card + (B (a + 6)).card := by
        exact h3
      omega
    have hS_indep : ∀ u ∈ S a, ∀ v ∈ S a, ¬ G.Adj u v := by
      intro u hu v hv hadj
      rw [Finset.mem_filter] at hu hv
      rw [vegaBorder_adj_iff (by omega : 2 ≤ 3) hV (hWb u hu.1) (hWb v hv.1)] at hadj
      have := vegaBorderPos_lt (by omega : 2 ≤ 3) (f u) (hWb u hu.1)
      have := vegaBorderPos_lt (by omega : 2 ≤ 3) (f v) (hWb v hv.1)
      simp only [cdist] at hu hv hadj
      split_ifs at hu hv hadj <;> omega
    have hB_indep : ∀ k, ∀ u ∈ B k, ∀ v ∈ B k, ¬ G.Adj u v := by
      intro k u hu v hv hadj
      rw [Finset.mem_filter] at hu hv
      rw [vegaBorder_adj_iff (by omega : 2 ≤ 3) hV (hWb u hu.1) (hWb v hv.1)] at hadj
      simp only [cdist, hu.2, hv.2] at hadj
      split_ifs at hadj <;> omega
    rcases hor with hright | hleft
    · -- Take S a ∪ R where R ⊆ B (a + 3) of size m - t
      obtain ⟨R, hRB, hRcard⟩ := Finset.exists_subset_card_eq (show m - t ≤ (B (a + 3)).card by omega)
      have hdisj : Disjoint (S a) R := by
        rw [Finset.disjoint_left]; intro u hu hR
        have huB := hRB hR
        rw [Finset.mem_filter] at hu huB
        simp only [cdist, huB.2] at hu
        split_ifs at hu <;> omega
      refine ⟨S a ∪ R, Finset.union_subset (Finset.filter_subset _ _) (hRB.trans (Finset.filter_subset _ _)),
        by rw [Finset.card_union_of_disjoint hdisj, hSa, hRcard]; omega, ?_⟩
      -- Only edges are between B a and R
      have hsub : ((S a ∪ R) ×ˢ (S a ∪ R)).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2) ⊆
          (B a ×ˢ R) ∪ (R ×ˢ B a) := by
        intro ⟨u, v⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union] at hp
        rcases hp with ⟨⟨hu | hu, hv | hv⟩, hadj⟩
        · exact False.elim (hS_indep u hu v hv hadj)
        · apply Finset.mem_union_left; refine Finset.mem_product.mpr ⟨?_, hv⟩
          have hvB := hRB hv
          rw [Finset.mem_filter] at hu hvB ⊢
          refine ⟨hu.1, ?_⟩
          rw [vegaBorder_adj_iff (by omega : 2 ≤ 3) hV (hWb u hu.1) (hWb v hvB.1)] at hadj
          have := vegaBorderPos_lt (by omega : 2 ≤ 3) (f u) (hWb u hu.1)
          simp only [cdist, hvB.2] at hu hadj
          dsimp only at *; split_ifs at hu hadj <;> omega
        · apply Finset.mem_union_right; refine Finset.mem_product.mpr ⟨hu, ?_⟩
          have huB := hRB hu
          rw [Finset.mem_filter] at hv huB ⊢
          refine ⟨hv.1, ?_⟩
          rw [vegaBorder_adj_iff (by omega : 2 ≤ 3) hV (hWb u huB.1) (hWb v hv.1)] at hadj
          have := vegaBorderPos_lt (by omega : 2 ≤ 3) (f v) (hWb v hv.1)
          simp only [cdist, huB.2] at hv hadj
          dsimp only at *; split_ifs at hv hadj <;> omega
        · exact False.elim (hB_indep (a + 3) u (hRB hu) v (hRB hv) hadj)
      have hord : (((S a ∪ R) ×ˢ (S a ∪ R)).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤
          2 * ((B a).card * (m - t)) := by
        calc (((S a ∪ R) ×ˢ (S a ∪ R)).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card
            ≤ ((B a ×ˢ R) ∪ (R ×ˢ B a)).card := Finset.card_le_card hsub
          _ ≤ (B a ×ˢ R).card + (R ×ˢ B a).card := Finset.card_union_le _ _
          _ = 2 * ((B a).card * (m - t)) := by rw [Finset.card_product, Finset.card_product, hRcard]; ring
      have hBa := hB_bound a
      calc 1000 * (((S a ∪ R) ×ˢ (S a ∪ R)).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card
          ≤ 1000 * (2 * ((B a).card * (m - t))) := Nat.mul_le_mul_left 1000 hord
        _ ≤ 178 * m ^ 2 := by
            have hmt : 4 * (m - t) ≤ m := by omega
            nlinarith
    · -- Take S a ∪ L where L ⊆ B (a + 7) of size m - t
      obtain ⟨Lset, hLB, hLcard⟩ := Finset.exists_subset_card_eq (show m - t ≤ (B (a + 7)).card by omega)
      have hdisj : Disjoint (S a) Lset := by
        rw [Finset.disjoint_left]; intro u hu hL
        have huB := hLB hL
        rw [Finset.mem_filter] at hu huB
        simp only [cdist, huB.2] at hu
        split_ifs at hu <;> omega
      refine ⟨S a ∪ Lset, Finset.union_subset (Finset.filter_subset _ _) (hLB.trans (Finset.filter_subset _ _)),
        by rw [Finset.card_union_of_disjoint hdisj, hSa, hLcard]; omega, ?_⟩
      -- Only edges are between B (a + 2) and Lset
      have hsub : ((S a ∪ Lset) ×ˢ (S a ∪ Lset)).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2) ⊆
          (B (a + 2) ×ˢ Lset) ∪ (Lset ×ˢ B (a + 2)) := by
        intro ⟨u, v⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union] at hp
        rcases hp with ⟨⟨hu | hu, hv | hv⟩, hadj⟩
        · exact False.elim (hS_indep u hu v hv hadj)
        · apply Finset.mem_union_left; refine Finset.mem_product.mpr ⟨?_, hv⟩
          have hvB := hLB hv
          rw [Finset.mem_filter] at hu hvB ⊢
          refine ⟨hu.1, ?_⟩
          rw [vegaBorder_adj_iff (by omega : 2 ≤ 3) hV (hWb u hu.1) (hWb v hvB.1)] at hadj
          have := vegaBorderPos_lt (by omega : 2 ≤ 3) (f u) (hWb u hu.1)
          simp only [cdist, hvB.2] at hu hadj
          dsimp only at *; split_ifs at hu hadj <;> omega
        · apply Finset.mem_union_right; refine Finset.mem_product.mpr ⟨hu, ?_⟩
          have huB := hLB hu
          rw [Finset.mem_filter] at hv huB ⊢
          refine ⟨hv.1, ?_⟩
          rw [vegaBorder_adj_iff (by omega : 2 ≤ 3) hV (hWb u huB.1) (hWb v hv.1)] at hadj
          have := vegaBorderPos_lt (by omega : 2 ≤ 3) (f v) (hWb v hv.1)
          simp only [cdist, huB.2] at hv hadj
          dsimp only at *; split_ifs at hv hadj <;> omega
        · exact False.elim (hB_indep (a + 7) u (hLB hu) v (hLB hv) hadj)
      have hord : (((S a ∪ Lset) ×ˢ (S a ∪ Lset)).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤
          2 * ((B (a + 2)).card * (m - t)) := by
        calc (((S a ∪ Lset) ×ˢ (S a ∪ Lset)).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card
            ≤ ((B (a + 2) ×ˢ Lset) ∪ (Lset ×ˢ B (a + 2))).card := Finset.card_le_card hsub
          _ ≤ (B (a + 2) ×ˢ Lset).card + (Lset ×ˢ B (a + 2)).card := Finset.card_union_le _ _
          _ = 2 * ((B (a + 2)).card * (m - t)) := by rw [Finset.card_product, Finset.card_product, hLcard]; ring
      have hBa2 := hB_bound (a + 2)
      calc 1000 * (((S a ∪ Lset) ×ˢ (S a ∪ Lset)).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card
          ≤ 1000 * (2 * ((B (a + 2)).card * (m - t))) := Nat.mul_le_mul_left 1000 hord
        _ ≤ 178 * m ^ 2 := by
            have hmt : 4 * (m - t) ≤ m := by omega
            nlinarith

-- Sparse subset for i >= 4 (in fact any i >= 2): 16 * ord(Q) <= 3 * m^2
lemma andrasfai_sparse_ge4 {n i : ℕ} (hi : 2 ≤ i) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {dY dR : Bool} {f : Fin n → VegaVertex i} (hV : VegaBlowup G dY dR f)
    (W : Finset (Fin n)) (m : ℕ) (hWcard : W.card = 2 * m)
    (hWb : ∀ u ∈ W, isBorder (f u)) :
    ∃ Q : Finset (Fin n), Q ⊆ W ∧ Q.card = m ∧
      16 * ((Q ×ˢ Q).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤ 3 * m ^ 2 := by
  set L := 3 * i - 1
  obtain ⟨a, ha, hmax, hge⟩ := andrasfai_exists_max hi W m hWcard hWb
  set t := (W.filter (fun u => cdist L a (vegaBorderPos (f u)) < i)).card
  by_cases ht34 : 3 * m ≤ 4 * t
  · obtain ⟨Q, hQW, hQcard, hQord⟩ := andrasfai_Qpm hi hV W m hWcard hWb a ha hmax
    refine ⟨Q, hQW, hQcard, ?_⟩
    by_cases htm : m ≤ t
    · have h0 : ((Q ×ˢ Q).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card = 0 := by
        have : t * (m - t) = 0 := by rw [Nat.sub_eq_zero_of_le htm, mul_zero]
        exact Nat.le_zero.mp (le_trans hQord (le_of_eq this))
      rw [h0]; omega
    · have : 16 * (t * (m - t)) ≤ 3 * m ^ 2 := by
        zify [show t ≤ m by omega] at ht34 ⊢
        nlinarith
      exact le_trans (Nat.mul_le_mul_left 16 hQord) this
  · -- 4 * t < 3 * m (hence t < m, and if m = 0 trivial)
    by_cases hm0 : m = 0
    · subst hm0; exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
    have hmpos : 0 < m := by omega
    have h2mpos : 0 < 2 * m := by omega
    have htlt : 4 * t < 3 * m := by omega
    have hge' : i * (2 * m) ≤ 3 * i * t := le_trans hge (Nat.mul_le_mul_right t (by omega))
    have h3t2m : 2 * m ≤ 3 * t := by nlinarith
    have mod_add_eq : ∀ x y : ℕ, x < 2 * m → y < 2 * m →
        (x + y) % (2 * m) = if x + y < 2 * m then x + y else x + y - 2 * m := fun x y hx hy => by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have mod_sub_eq : ∀ x y : ℕ, x < 2 * m → y < 2 * m →
        (x + 2 * m - y) % (2 * m) = if y ≤ x then x - y else x + 2 * m - y := fun x y hx hy => by
      split_ifs with h
      · rw [show x + 2 * m - y = (x - y) + 2 * m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    -- Sort all of W by vegaBorderPos
    let lst := W.toList.mergeSort (fun u v => decide (vegaBorderPos (f u) ≤ vegaBorderPos (f v)))
    have hperm : lst.Perm W.toList := List.mergeSort_perm _ _
    have hnodup : lst.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList W)
    have hlen : lst.length = 2 * m := by rw [hperm.length_eq, Finset.length_toList, hWcard]
    have hmem_lst : ∀ x, x ∈ lst ↔ x ∈ W := fun x => by rw [hperm.mem_iff, Finset.mem_toList]
    have hsorted : lst.Pairwise (fun u v => vegaBorderPos (f u) ≤ vegaBorderPos (f v)) := by
      have hpw := List.pairwise_mergeSort (le := fun u v => decide (vegaBorderPos (f u) ≤ vegaBorderPos (f v)))
        (by intro x y z hxy hyz; exact decide_eq_true (le_trans (of_decide_eq_true hxy) (of_decide_eq_true hyz)))
        (by intro x y; rcases le_total (vegaBorderPos (f x)) (vegaBorderPos (f y)) with h | h <;> simp [h])
        W.toList
      exact hpw.imp (fun h => of_decide_eq_true h)
    let σ : Fin (2 * m) → Fin n := fun idx => lst[idx.val]'(by omega)
    have hσ_inj : Function.Injective σ := by
      intro x y hxy; ext; exact (List.Nodup.getElem_inj_iff hnodup).mp hxy
    have hσ_mem : ∀ x, σ x ∈ W := fun x => (hmem_lst _).mp (List.getElem_mem _)
    have hσ_surj : ∀ u ∈ W, ∃ x : Fin (2 * m), σ x = u := by
      intro u hu
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ((hmem_lst u).mpr hu)
      exact ⟨⟨idx, by omega⟩, rfl⟩
    have hσ_mono : ∀ x y : Fin (2 * m), x.val ≤ y.val → vegaBorderPos (f (σ x)) ≤ vegaBorderPos (f (σ y)) := by
      intro x y hxy
      rcases eq_or_lt_of_le hxy with heq | hlt
      · have : x = y := Fin.ext heq; rw [this]
      · exact (List.pairwise_iff_getElem.mp hsorted) x.val y.val (by omega) (by omega) hlt
    let shift (r : Fin (2 * m)) (j : ℕ) : Fin (2 * m) := ⟨(r.val + j) % (2 * m), Nat.mod_lt _ h2mpos⟩
    have shift_val : ∀ (r : Fin (2 * m)) (j : ℕ), j < 2 * m →
        (shift r j).val = if r.val + j < 2 * m then r.val + j else r.val + j - 2 * m := fun r j hj =>
      mod_add_eq r.val j r.isLt hj
    let Q (r : Fin (2 * m)) : Finset (Fin n) := Finset.univ.image (fun j : Fin m => σ (shift r j.val))
    have hQ_sub : ∀ r, Q r ⊆ W := by
      intro r u hu; rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩; exact hσ_mem _
    have hQ_card : ∀ r, (Q r).card = m := by
      intro r
      rw [Finset.card_image_of_injective _ (fun j1 j2 heq => by
        have h1 := congrArg Fin.val (hσ_inj heq)
        rw [shift_val r j1.val (by omega), shift_val r j2.val (by omega)] at h1
        have := j1.isLt; have := j2.isLt
        ext; split_ifs at h1 <;> omega), Finset.card_fin]
    -- Check if any complement W \ Q r is independent
    by_cases hcomp : ∃ r : Fin (2 * m), (((W \ Q r) ×ˢ (W \ Q r)).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card = 0
    · obtain ⟨r, hr⟩ := hcomp
      refine ⟨W \ Q r, Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset (hQ_sub r), hWcard, hQ_card r]; omega, ?_⟩
      rw [hr]; omega
    push Not at hcomp
    -- Helper: for any r, every j < m has cdist L (pos (σ r)) (pos (σ (shift r j))) < 2 * i
    have hcd_lt_2i : ∀ (r : Fin (2 * m)) (j : Fin m),
        cdist L (vegaBorderPos (f (σ r))) (vegaBorderPos (f (σ (shift r j.val)))) < 2 * i := by
      intro r j
      by_contra hge2i
      push Not at hge2i
      have h0 : (((W \ Q r) ×ˢ (W \ Q r)).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ⟨u, v⟩ hp hadj
        rw [Finset.mem_product] at hp
        have huW : u ∈ W := (Finset.mem_sdiff.mp hp.1).1
        have hvW : v ∈ W := (Finset.mem_sdiff.mp hp.2).1
        have huQ : u ∉ Q r := (Finset.mem_sdiff.mp hp.1).2
        have hvQ : v ∉ Q r := (Finset.mem_sdiff.mp hp.2).2
        obtain ⟨xu, rfl⟩ := hσ_surj u huW
        obtain ⟨xv, rfl⟩ := hσ_surj v hvW
        have hpos_r := vegaBorderPos_lt hi (f (σ r)) (hWb _ (hσ_mem r))
        have hpos_j := vegaBorderPos_lt hi (f (σ (shift r j.val))) (hWb _ (hσ_mem _))
        have hpos_u := vegaBorderPos_lt hi (f (σ xu)) (hWb _ huW)
        have hpos_v := vegaBorderPos_lt hi (f (σ xv)) (hWb _ hvW)
        have hcd_out : ∀ x : Fin (2 * m), σ x ∉ Q r →
            cdist L (vegaBorderPos (f (σ r))) (vegaBorderPos (f (σ x))) ≥ 2 * i ∨
            vegaBorderPos (f (σ x)) = vegaBorderPos (f (σ r)) := by
          intro x hxQ
          have hnot : ∀ j' : Fin m, shift r j'.val ≠ x := fun j' h => hxQ (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, by rw [h]⟩)
          have hdx_ge : (x.val + 2 * m - r.val) % (2 * m) ≥ m := by
            by_contra hlt; push Not at hlt
            set d := (x.val + 2 * m - r.val) % (2 * m) with hd_def
            have hd : d = if r.val ≤ x.val then x.val - r.val else x.val + 2 * m - r.val :=
              mod_sub_eq x.val r.val x.isLt r.isLt
            apply hnot ⟨d, hlt⟩
            ext
            rw [shift_val r d (by omega), hd]
            split_ifs <;> omega
          rw [mod_sub_eq x.val r.val x.isLt r.isLt] at hdx_ge
          have hpos_x := vegaBorderPos_lt hi (f (σ x)) (hWb _ (hσ_mem x))
          have hsv := shift_val r j.val (by omega)
          by_cases hrj : r.val + j.val < 2 * m
          · have hjv : (shift r j.val).val = r.val + j.val := by rw [hsv, if_pos hrj]
            by_cases hrx : r.val ≤ x.val
            · have hm1 : vegaBorderPos (f (σ (shift r j.val))) ≤ vegaBorderPos (f (σ x)) :=
                hσ_mono (shift r j.val) x (by have := j.isLt; split_ifs at hdx_ge <;> omega)
              have hm0 : vegaBorderPos (f (σ r)) ≤ vegaBorderPos (f (σ (shift r j.val))) :=
                hσ_mono r (shift r j.val) (by omega)
              simp only [cdist, L] at hge2i ⊢; split_ifs at hge2i ⊢ <;> omega
            · have hm1 : vegaBorderPos (f (σ x)) ≤ vegaBorderPos (f (σ r)) := hσ_mono x r (by omega)
              have hm0 : vegaBorderPos (f (σ r)) ≤ vegaBorderPos (f (σ (shift r j.val))) :=
                hσ_mono r (shift r j.val) (by omega)
              simp only [cdist, L] at hge2i ⊢; split_ifs at hge2i ⊢ <;> omega
          · have hjv : (shift r j.val).val = r.val + j.val - 2 * m := by rw [hsv, if_neg hrj]
            have hrx : x.val < r.val := by split_ifs at hdx_ge <;> omega
            have hm1 : vegaBorderPos (f (σ (shift r j.val))) ≤ vegaBorderPos (f (σ x)) :=
              hσ_mono (shift r j.val) x (by have := j.isLt; split_ifs at hdx_ge <;> omega)
            have hm2 : vegaBorderPos (f (σ x)) ≤ vegaBorderPos (f (σ r)) := hσ_mono x r (by omega)
            simp only [cdist, L] at hge2i ⊢; split_ifs at hge2i ⊢ <;> omega
        have hu_cd := hcd_out xu huQ
        have hv_cd := hcd_out xv hvQ
        rw [vegaBorder_adj_iff hi hV (hWb _ huW) (hWb _ hvW)] at hadj
        simp only [cdist, L] at hu_cd hv_cd hadj
        rcases hu_cd with hu1 | hu2 <;> rcases hv_cd with hv1 | hv2
        · split_ifs at hu1 hv1 hadj ⊢ <;> omega
        · split_ifs at hu1 hadj ⊢ <;> omega
        · split_ifs at hv1 hadj ⊢ <;> omega
        · split_ifs at hadj ⊢ <;> omega
      exact hcomp r h0
    -- Helper: cdist from σ r is monotone along j ∈ Fin m
    have hcd_mono : ∀ (r : Fin (2 * m)) (j1 j2 : Fin m), j1.val ≤ j2.val →
        cdist L (vegaBorderPos (f (σ r))) (vegaBorderPos (f (σ (shift r j1.val)))) ≤
        cdist L (vegaBorderPos (f (σ r))) (vegaBorderPos (f (σ (shift r j2.val)))) := by
      intro r j1 j2 hj
      have hpr := vegaBorderPos_lt hi (f (σ r)) (hWb _ (hσ_mem r))
      have hp1 := vegaBorderPos_lt hi (f (σ (shift r j1.val))) (hWb _ (hσ_mem _))
      have hp2 := vegaBorderPos_lt hi (f (σ (shift r j2.val))) (hWb _ (hσ_mem _))
      have hlt1 := hcd_lt_2i r j1
      have hlt2 := hcd_lt_2i r j2
      have := r.isLt; have := j1.isLt; have := j2.isLt
      have hs1 := shift_val r j1.val (by omega)
      have hs2 := shift_val r j2.val (by omega)
      have hlt_wrap : ¬ r.val + j2.val < 2 * m →
          vegaBorderPos (f (σ (shift r j2.val))) < vegaBorderPos (f (σ r)) := by
        intro h2
        have hle : vegaBorderPos (f (σ (shift r j2.val))) ≤ vegaBorderPos (f (σ r)) :=
          hσ_mono (shift r j2.val) r (by rw [hs2, if_neg h2]; omega)
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · exfalso
          let img := (Finset.univ : Finset (Fin m)).image (fun d : Fin m => σ ⟨r.val - d.val, by omega⟩)
          have himg_sub : img ⊆ W.filter (fun u => cdist (3 * i - 1) (vegaBorderPos (f (σ r))) (vegaBorderPos (f u)) < i) := by
            intro u hu
            rcases Finset.mem_image.mp hu with ⟨d, _, rfl⟩
            have hd_lt := d.isLt
            have h1x : vegaBorderPos (f (σ (shift r j2.val))) ≤ vegaBorderPos (f (σ ⟨r.val - d.val, by omega⟩)) :=
              hσ_mono _ _ (by rw [hs2, if_neg h2]; dsimp; omega)
            have h2x : vegaBorderPos (f (σ ⟨r.val - d.val, by omega⟩)) ≤ vegaBorderPos (f (σ r)) :=
              hσ_mono _ _ (by dsimp; omega)
            have heqx : vegaBorderPos (f (σ ⟨r.val - d.val, by omega⟩)) = vegaBorderPos (f (σ r)) := by omega
            refine Finset.mem_filter.mpr ⟨hσ_mem _, ?_⟩
            rw [heqx]; simp only [cdist, le_refl, ↓reduceIte, Nat.sub_self]; omega
          have himg_card : img.card = m := by
            rw [Finset.card_image_of_injective _ (fun d1 d2 h => by
              have hval := congrArg Fin.val (hσ_inj h)
              dsimp at hval
              have := d1.isLt; have := d2.isLt
              exact Fin.ext (by omega)), Finset.card_fin]
          have hle_t := le_trans (Finset.card_le_card himg_sub) (hmax (vegaBorderPos (f (σ r))) hpr)
          omega
      by_cases h1 : r.val + j1.val < 2 * m
      · by_cases h2 : r.val + j2.val < 2 * m
        · have hm0 : vegaBorderPos (f (σ r)) ≤ vegaBorderPos (f (σ (shift r j1.val))) :=
            hσ_mono r (shift r j1.val) (by rw [hs1, if_pos h1]; omega)
          have hm12 : vegaBorderPos (f (σ (shift r j1.val))) ≤ vegaBorderPos (f (σ (shift r j2.val))) :=
            hσ_mono (shift r j1.val) (shift r j2.val) (by rw [hs1, if_pos h1, hs2, if_pos h2]; omega)
          simp only [cdist, L] at *; split_ifs at * <;> omega
        · have hm1 : vegaBorderPos (f (σ r)) ≤ vegaBorderPos (f (σ (shift r j1.val))) :=
            hσ_mono r (shift r j1.val) (by rw [hs1, if_pos h1]; omega)
          have hm2 : vegaBorderPos (f (σ (shift r j2.val))) < vegaBorderPos (f (σ r)) := hlt_wrap h2
          simp only [cdist, L] at hlt1 hlt2 ⊢; split_ifs at hlt1 hlt2 ⊢ <;> omega
      · have hm12 : vegaBorderPos (f (σ (shift r j1.val))) ≤ vegaBorderPos (f (σ (shift r j2.val))) :=
          hσ_mono (shift r j1.val) (shift r j2.val) (by rw [hs1, if_neg h1, hs2, if_neg (by omega)]; omega)
        have hm2 : vegaBorderPos (f (σ (shift r j2.val))) < vegaBorderPos (f (σ r)) := hlt_wrap (by omega)
        simp only [cdist, L] at hlt1 hlt2 ⊢; split_ifs at hlt1 hlt2 ⊢ <;> omega
    -- Define k(r) = card {d ∈ [1, m) : G.Adj (σ r) (σ (shift r d))}
    let k (r : Fin (2 * m)) : ℕ := ((Finset.Ico 1 m).filter (fun d => G.Adj (σ r) (σ (shift r d)))).card
    -- Bound 1: k r ≤ 2 * t - m - 1 (so 2 * k r + 1 ≤ 4 * t - 2 * m - 1)
    have hk_le : ∀ r : Fin (2 * m), k r + (2 * m - 2 * t) + 1 ≤ m := by
      intro r
      let p0 := vegaBorderPos (f (σ r))
      have hp0 : p0 < L := vegaBorderPos_lt hi (f (σ r)) (hWb _ (hσ_mem r))
      let Mset := W.filter (fun u => 0 < cdist L p0 (vegaBorderPos (f u)) ∧ cdist L p0 (vegaBorderPos (f u)) < i)
      let S2 := W.filter (fun u => cdist L ((p0 + i) % L) (vegaBorderPos (f u)) < i)
      let S3 := W.filter (fun u => cdist L ((p0 + 2 * i) % L) (vegaBorderPos (f u)) < i)
      have hM_card : 2 * m - 2 * t ≤ Mset.card := by
        have hcov : W ⊆ Mset ∪ S2 ∪ S3 := by
          intro u hu
          have hpu := vegaBorderPos_lt hi (f u) (hWb u hu)
          simp only [Mset, S2, S3, Finset.mem_union, Finset.mem_filter]
          have hpos_L : 0 < L := by omega
          by_cases h1 : 0 < cdist L p0 (vegaBorderPos (f u)) ∧ cdist L p0 (vegaBorderPos (f u)) < i
          · left; left; exact ⟨hu, h1⟩
          · by_cases h2 : cdist L p0 (vegaBorderPos (f u)) < 2 * i ∧ cdist L p0 (vegaBorderPos (f u)) ≥ i
            · left; right; refine ⟨hu, ?_⟩
              have hmod : (p0 + i) % L = if p0 + i < L then p0 + i else p0 + i - L := by
                split_ifs with h
                · exact Nat.mod_eq_of_lt h
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hmod]; simp only [cdist, L] at h2 ⊢; split_ifs at h2 ⊢ <;> omega
            · right; refine ⟨hu, ?_⟩
              have hmod : (p0 + 2 * i) % L = if p0 + 2 * i < L then p0 + 2 * i else p0 + 2 * i - L := by
                split_ifs with h
                · exact Nat.mod_eq_of_lt h
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hmod]; simp only [cdist, L] at h1 h2 ⊢; split_ifs at h1 h2 ⊢ <;> omega
        have hle1 : W.card ≤ Mset.card + S2.card + S3.card := by
          calc W.card ≤ (Mset ∪ S2 ∪ S3).card := Finset.card_le_card hcov
            _ ≤ (Mset ∪ S2).card + S3.card := Finset.card_union_le _ _
            _ ≤ Mset.card + S2.card + S3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        have h2 : S2.card ≤ t := hmax ((p0 + i) % L) (Nat.mod_lt _ (by omega))
        have h3 : S3.card ≤ t := hmax ((p0 + 2 * i) % L) (Nat.mod_lt _ (by omega))
        omega
      -- Every u ∈ Mset ∪ {σ r} is in Q r and non-adjacent to σ r!
      have hMsub : insert (σ r) Mset ⊆ (Q r).filter (fun u => ¬ G.Adj (σ r) u) := by
        intro u hu
        rw [Finset.mem_filter]
        simp only [Finset.mem_insert] at hu
        rcases hu with rfl | huM
        · refine ⟨Finset.mem_image.mpr ⟨⟨0, hmpos⟩, Finset.mem_univ _, ?_⟩, G.loopless.irrefl _⟩
          congr 1; ext; simp [shift, Nat.mod_eq_of_lt r.isLt]
        · rw [Finset.mem_filter] at huM
          have hna : ¬ G.Adj (σ r) u := by
            rw [vegaBorder_adj_iff hi hV (hWb _ (hσ_mem r)) (hWb u huM.1)]
            dsimp [L, p0] at huM; omega
          refine ⟨?_, hna⟩
          by_contra huQ
          obtain ⟨xu, rfl⟩ := hσ_surj u huM.1
          have hnot : ∀ j' : Fin m, shift r j'.val ≠ xu := fun j' h => huQ (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, by rw [h]⟩)
          have hdx_ge : (xu.val + 2 * m - r.val) % (2 * m) ≥ m := by
            by_contra hlt; push Not at hlt
            set d := (xu.val + 2 * m - r.val) % (2 * m) with hd_def
            have hd : d = if r.val ≤ xu.val then xu.val - r.val else xu.val + 2 * m - r.val :=
              mod_sub_eq xu.val r.val xu.isLt r.isLt
            apply hnot ⟨d, hlt⟩
            ext; rw [shift_val r d (by omega), hd]
            split_ifs <;> omega
          rw [mod_sub_eq xu.val r.val xu.isLt r.isLt] at hdx_ge
          have hcd_all : ∀ j : Fin m, cdist L p0 (vegaBorderPos (f (σ (shift r j.val)))) ≤ cdist L p0 (vegaBorderPos (f (σ xu))) := by
            intro j
            have hpv := vegaBorderPos_lt hi (f (σ (shift r j.val))) (hWb _ (hσ_mem _))
            have hpu := vegaBorderPos_lt hi (f (σ xu)) (hWb _ huM.1)
            have hcd_v := hcd_lt_2i r j
            have hsv := shift_val r j.val (by omega)
            by_cases hrj : r.val + j.val < 2 * m
            · have hm1 : vegaBorderPos (f (σ r)) ≤ vegaBorderPos (f (σ (shift r j.val))) :=
                hσ_mono r (shift r j.val) (by rw [hsv, if_pos hrj]; omega)
              by_cases hrx : r.val ≤ xu.val
              · have hm2 : vegaBorderPos (f (σ (shift r j.val))) ≤ vegaBorderPos (f (σ xu)) :=
                  hσ_mono (shift r j.val) xu (by rw [hsv, if_pos hrj]; have := j.isLt; split_ifs at hdx_ge <;> omega)
                simp only [cdist, p0, L] at huM ⊢; split_ifs at huM ⊢ <;> omega
              · have hm2 : vegaBorderPos (f (σ xu)) ≤ vegaBorderPos (f (σ r)) :=
                  hσ_mono xu r (by omega)
                simp only [cdist, p0, L] at huM hcd_v ⊢; split_ifs at huM hcd_v ⊢ <;> omega
            · have hrx : xu.val < r.val := by split_ifs at hdx_ge <;> omega
              have hm1 : vegaBorderPos (f (σ (shift r j.val))) ≤ vegaBorderPos (f (σ xu)) :=
                hσ_mono (shift r j.val) xu (by rw [hsv, if_neg hrj]; have := j.isLt; split_ifs at hdx_ge <;> omega)
              have hm2 : vegaBorderPos (f (σ xu)) ≤ vegaBorderPos (f (σ r)) := hσ_mono xu r (by omega)
              simp only [cdist, p0, L] at huM hcd_v ⊢; split_ifs at huM hcd_v ⊢ <;> omega
          have hQ_in : Q r ⊆ W.filter (fun v => cdist L p0 (vegaBorderPos (f v)) < i) := by
            intro v hv
            rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
            exact Finset.mem_filter.mpr ⟨hσ_mem _, lt_of_le_of_lt (hcd_all j) huM.2.2⟩
          have hle := Finset.card_le_card hQ_in
          have hmt := hmax p0 hp0
          rw [hQ_card r] at hle; dsimp [L] at hle; omega
      have hsr_not : σ r ∉ Mset := by
        simp only [Mset, Finset.mem_filter, p0, cdist, le_refl, ↓reduceIte, Nat.sub_self, lt_self_iff_false]; tauto
      have hna_card : ((Q r).filter (fun u => ¬ G.Adj (σ r) u)).card = m - k r := by
        have hpart := Finset.card_filter_add_card_filter_not (s := Q r) (p := fun u => G.Adj (σ r) u)
        have hka : ((Q r).filter (fun u => G.Adj (σ r) u)).card = k r := by
          apply Finset.card_bij (fun u hu => (Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hu).1)).val)
          · intro u hu
            set j := Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hu).1)
            have hj := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hu).1)
            have hadj : G.Adj (σ r) (σ (shift r j.val)) := by rw [hj.2]; exact (Finset.mem_filter.mp hu).2
            have hjpos : 1 ≤ j.val := by
              by_contra h0; have hj0 : j.val = 0 := by omega
              rw [hj0] at hadj
              have : shift r 0 = r := by ext; simp [shift, Nat.mod_eq_of_lt r.isLt]
              rw [this] at hadj; exact G.loopless.irrefl _ hadj
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hjpos, j.isLt⟩, hadj⟩
          · intro u1 hu1 u2 hu2 heq
            have h1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hu1).1)).2
            have h2 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hu2).1)).2
            rw [← h1, ← h2, heq]
          · intro d hd
            rw [Finset.mem_filter, Finset.mem_Ico] at hd
            have hmem : σ (shift r d) ∈ (Q r).filter (fun u => G.Adj (σ r) u) :=
              Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨d, hd.1.2⟩, Finset.mem_univ _, rfl⟩, hd.2⟩
            refine ⟨σ (shift r d), hmem, ?_⟩
            set j := Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hmem).1)
            have hj := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hmem).1)).2
            have hsh := congrArg Fin.val (hσ_inj hj)
            rw [shift_val r j.val (by omega), shift_val r d (by omega)] at hsh
            have := j.isLt; split_ifs at hsh <;> omega
        rw [hQ_card r, hka] at hpart; omega
      have hcard_le := Finset.card_le_card hMsub
      rw [Finset.card_insert_of_notMem hsr_not, hna_card] at hcard_le
      omega
    -- Bound 2: ∑ r, k r ≤ m * t
    have hsum_k : ∑ r : Fin (2 * m), k r ≤ m * t := by
      have hdeg_le : ∀ u ∈ W, (W.filter (fun v => G.Adj u v)).card ≤ t := by
        intro u hu
        have hpu := vegaBorderPos_lt hi (f u) (hWb u hu)
        have hsub : W.filter (fun v => G.Adj u v) ⊆ W.filter (fun v => cdist L ((vegaBorderPos (f u) + i) % L) (vegaBorderPos (f v)) < i) := by
          intro v hv
          rw [Finset.mem_filter] at hv ⊢
          refine ⟨hv.1, ?_⟩
          have hpv := vegaBorderPos_lt hi (f v) (hWb v hv.1)
          rw [vegaBorder_adj_iff hi hV (hWb u hu) (hWb v hv.1)] at hv
          have hmod : (vegaBorderPos (f u) + i) % L = if vegaBorderPos (f u) + i < L then vegaBorderPos (f u) + i else vegaBorderPos (f u) + i - L := by
            split_ifs with h
            · exact Nat.mod_eq_of_lt h
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod]; simp only [cdist, L] at hv ⊢; split_ifs at hv ⊢ <;> omega
        exact le_trans (Finset.card_le_card hsub) (hmax ((vegaBorderPos (f u) + i) % L) (Nat.mod_lt _ (by omega)))
      have hW_edges : ((W ×ˢ W).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤ 2 * m * t := by
        have h1 : ((W ×ˢ W).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card =
            ∑ u ∈ W, (W.filter (fun v => G.Adj u v)).card := by
          rw [← Finset.card_sigma]
          apply Finset.card_bij (fun p _ => ⟨p.1, p.2⟩)
          · intro ⟨u, v⟩ hp; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at hp ⊢; exact ⟨hp.1.1, hp.1.2, hp.2⟩
          · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h; simp only [Sigma.mk.injEq, heq_eq_eq] at h; exact Prod.ext h.1 h.2
          · intro ⟨u, v⟩ h; simp only [Finset.mem_sigma, Finset.mem_filter] at h
            exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1, h.2.1⟩, h.2.2⟩, rfl⟩
        rw [h1]
        calc ∑ u ∈ W, (W.filter (fun v => G.Adj u v)).card ≤ ∑ _u ∈ W, t := Finset.sum_le_sum (fun u hu => hdeg_le u hu)
          _ = W.card * t := by simp
          _ = 2 * m * t := by rw [hWcard]
      -- Each (r, d) with d ∈ [1, m) and G.Adj (σ r) (σ (shift r d)) gives TWO distinct ordered edges:
      -- (σ r, σ (shift r d)) and (σ (shift r d), σ r)!
      let P1 := (Finset.univ : Finset (Fin (2 * m))).sigma (fun r => (Finset.Ico 1 m).filter (fun d => G.Adj (σ r) (σ (shift r d))))
      have hP1_card : P1.card = ∑ r : Fin (2 * m), k r := Finset.card_sigma _ _
      let f1 : (Σ _ : Fin (2 * m), ℕ) → Fin n × Fin n := fun p => (σ p.1, σ (shift p.1 p.2))
      let f2 : (Σ _ : Fin (2 * m), ℕ) → Fin n × Fin n := fun p => (σ (shift p.1 p.2), σ p.1)
      have hf1_inj : Set.InjOn f1 P1 := by
        intro ⟨r1, d1⟩ h1 ⟨r2, d2⟩ h2 heq
        simp only [P1, Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_Ico] at h1 h2
        have hr : r1 = r2 := hσ_inj (congrArg Prod.fst heq)
        subst hr
        have hd := congrArg Fin.val (hσ_inj (congrArg Prod.snd heq))
        rw [shift_val r1 d1 (by omega), shift_val r1 d2 (by omega)] at hd
        have : d1 = d2 := by split_ifs at hd <;> omega
        subst this; rfl
      have hf2_inj : Set.InjOn f2 P1 := by
        intro ⟨r1, d1⟩ h1 ⟨r2, d2⟩ h2 heq
        simp only [P1, Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_Ico] at h1 h2
        have hr : r1 = r2 := hσ_inj (congrArg Prod.snd heq)
        subst hr
        have hd := congrArg Fin.val (hσ_inj (congrArg Prod.fst heq))
        rw [shift_val r1 d1 (by omega), shift_val r1 d2 (by omega)] at hd
        have : d1 = d2 := by split_ifs at hd <;> omega
        subst this; rfl
      have hdisj : Disjoint (P1.image f1) (P1.image f2) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨⟨r1, d1⟩, h1, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨⟨r2, d2⟩, h2, heq⟩
        simp only [P1, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_Ico] at h1 h2
        have v1 := congrArg Fin.val (hσ_inj (congrArg Prod.fst heq))
        have v2 := congrArg Fin.val (hσ_inj (congrArg Prod.snd heq))
        dsimp only [f1, f2] at v1 v2
        rw [shift_val r2 d2 (by omega)] at v1
        rw [shift_val r1 d1 (by omega)] at v2
        have := r1.isLt; have := r2.isLt
        split_ifs at v1 v2 <;> omega
      have hsub : (P1.image f1) ∪ (P1.image f2) ⊆ (W ×ˢ W).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2) := by
        intro ⟨u, v⟩ h
        rcases Finset.mem_union.mp h with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨⟨r, d⟩, hp, heq⟩
          simp only [P1, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hσ_mem _, hσ_mem _⟩, hp.2⟩
        · rcases Finset.mem_image.mp h2 with ⟨⟨r, d⟩, hp, heq⟩
          simp only [P1, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hσ_mem _, hσ_mem _⟩, hp.2.symm⟩
      have h2le : 2 * ∑ r : Fin (2 * m), k r ≤ 2 * m * t := by
        calc 2 * ∑ r : Fin (2 * m), k r = P1.card + P1.card := by rw [hP1_card]; omega
          _ = (P1.image f1).card + (P1.image f2).card := by
            rw [Finset.card_image_of_injOn hf1_inj, Finset.card_image_of_injOn hf2_inj]
          _ = ((P1.image f1) ∪ (P1.image f2)).card := (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ ((W ×ˢ W).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card := Finset.card_le_card hsub
          _ ≤ 2 * m * t := hW_edges
      linarith
    -- Bound 3: ∑ r, ord (Q r) = 2 * ∑ a, ∑ d ∈ (Ico 1 m).filter (adj a), (m - d) <= ∑ a, k a * (k a + 1)
    have hsum_Q : ∑ r : Fin (2 * m), ((Q r ×ˢ Q r).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤
        ∑ a : Fin (2 * m), k a * (k a + 1) := by
      have hQ_ord : ∀ r : Fin (2 * m), ((Q r ×ˢ Q r).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card =
          2 * ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter
            (fun p => p.1.val < p.2.val ∧ G.Adj (σ (shift r p.1.val)) (σ (shift r p.2.val)))).card := by
        intro r
        let Slt := (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter
          (fun p => p.1.val < p.2.val ∧ G.Adj (σ (shift r p.1.val)) (σ (shift r p.2.val)))
        let g1 : Fin m × Fin m → Fin n × Fin n := fun p => (σ (shift r p.1.val), σ (shift r p.2.val))
        let g2 : Fin m × Fin m → Fin n × Fin n := fun p => (σ (shift r p.2.val), σ (shift r p.1.val))
        have hg1 : Set.InjOn g1 Slt := by
          intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ heq
          have ha := congrArg Fin.val (hσ_inj (congrArg Prod.fst heq))
          have hb := congrArg Fin.val (hσ_inj (congrArg Prod.snd heq))
          dsimp only [g1] at ha hb
          rw [shift_val r a1.val (by omega), shift_val r a2.val (by omega)] at ha
          rw [shift_val r b1.val (by omega), shift_val r b2.val (by omega)] at hb
          have := r.isLt; have := a1.isLt; have := a2.isLt; have := b1.isLt; have := b2.isLt
          exact Prod.ext (Fin.ext (by dsimp only; split_ifs at ha <;> omega)) (Fin.ext (by dsimp only; split_ifs at hb <;> omega))
        have hg2 : Set.InjOn g2 Slt := by
          intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ heq
          have ha := congrArg Fin.val (hσ_inj (congrArg Prod.snd heq))
          have hb := congrArg Fin.val (hσ_inj (congrArg Prod.fst heq))
          dsimp only [g2] at ha hb
          rw [shift_val r a1.val (by omega), shift_val r a2.val (by omega)] at ha
          rw [shift_val r b1.val (by omega), shift_val r b2.val (by omega)] at hb
          have := r.isLt; have := a1.isLt; have := a2.isLt; have := b1.isLt; have := b2.isLt
          exact Prod.ext (Fin.ext (by dsimp only; split_ifs at ha <;> omega)) (Fin.ext (by dsimp only; split_ifs at hb <;> omega))
        have hdisj : Disjoint (Slt.image g1) (Slt.image g2) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases Finset.mem_image.mp hp1 with ⟨⟨a1, b1⟩, h1, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨⟨a2, b2⟩, h2, heq⟩
          simp only [Slt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
          have e1 := congrArg Fin.val (hσ_inj (congrArg Prod.fst heq))
          have e2 := congrArg Fin.val (hσ_inj (congrArg Prod.snd heq))
          rw [shift_val r b2.val (by omega), shift_val r a1.val (by omega)] at e1
          rw [shift_val r a2.val (by omega), shift_val r b1.val (by omega)] at e2
          have := r.isLt; have := a1.isLt; have := a2.isLt; have := b1.isLt; have := b2.isLt
          split_ifs at e1 e2 <;> omega
        have heq_set : (Q r ×ˢ Q r).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2) =
            (Slt.image g1) ∪ (Slt.image g2) := by
          ext ⟨u, v⟩
          simp only [Q, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Slt, g1, g2]
          constructor
          · rintro ⟨⟨⟨j1, rfl⟩, ⟨j2, rfl⟩⟩, hadj⟩
            have hne : j1.val ≠ j2.val := fun h => G.ne_of_adj hadj (by rw [h])
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · left; exact ⟨(j1, j2), ⟨hlt, hadj⟩, rfl⟩
            · right; exact ⟨(j2, j1), ⟨hgt, hadj.symm⟩, rfl⟩
          · rintro (⟨⟨j1, j2⟩, ⟨_, hadj⟩, heq⟩ | ⟨⟨j1, j2⟩, ⟨_, hadj⟩, heq⟩)
            · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨⟨⟨j1, rfl⟩, ⟨j2, rfl⟩⟩, hadj⟩
            · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨⟨⟨j2, rfl⟩, ⟨j1, rfl⟩⟩, hadj.symm⟩
        rw [heq_set, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hg1, Finset.card_image_of_injOn hg2]; dsimp only [Slt]; omega
      simp_rw [hQ_ord, ← Finset.mul_sum]
      -- Double count: ∑ r, card {(j1 < j2) : adj (σ (shift r j1)) (σ (shift r j2))} = ∑ a, ∑ d ∈ (Ico 1 m).filter (adj a), (m - d)
      have hdouble : ∑ r : Fin (2 * m), ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter
          (fun p => p.1.val < p.2.val ∧ G.Adj (σ (shift r p.1.val)) (σ (shift r p.2.val)))).card =
          ∑ a : Fin (2 * m), ∑ d ∈ (Finset.Ico 1 m).filter (fun d => G.Adj (σ a) (σ (shift a d))), (m - d) := by
        rw [← Finset.card_sigma]
        have hrhs : ∑ a : Fin (2 * m), ∑ d ∈ (Finset.Ico 1 m).filter (fun d => G.Adj (σ a) (σ (shift a d))), (m - d) =
            (((Finset.univ : Finset (Fin (2 * m))).sigma (fun a => (Finset.Ico 1 m).filter (fun d => G.Adj (σ a) (σ (shift a d))))).sigma
              (fun p => Finset.range (m - p.2))).card := by
          rw [Finset.card_sigma, Finset.sum_sigma]
          simp [Finset.card_range]
        rw [hrhs]
        apply Finset.card_bij (fun x _ => ⟨⟨shift x.1 x.2.1.val, x.2.2.val - x.2.1.val⟩, x.2.1.val⟩)
        · intro ⟨r, ⟨j1, j2⟩⟩ hx
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Ico, Finset.mem_range] at hx ⊢
          have hsh : shift (shift r j1.val) (j2.val - j1.val) = shift r j2.val := by
            ext; dsimp [shift]; rw [Nat.mod_add_mod, show r.val + j1.val + (j2.val - j1.val) = r.val + j2.val by omega]
          rw [hsh]
          have := j1.isLt; have := j2.isLt
          exact ⟨⟨⟨by omega, by omega⟩, hx.2⟩, by omega⟩
        · intro ⟨r1, ⟨j1, j2⟩⟩ h1 ⟨r2, ⟨j1', j2'⟩⟩ h2 heq
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
          have hj1 : j1.val = j1'.val := by simpa using congrArg Sigma.snd heq
          have hj1e : j1 = j1' := Fin.ext hj1
          subst hj1e
          have hfst := congrArg Sigma.fst heq
          have hsh : shift r1 j1.val = shift r2 j1.val := by simpa using congrArg Sigma.fst hfst
          have hd : j2.val - j1.val = j2'.val - j1.val := by simpa using congrArg Sigma.snd hfst
          have hj2e : j2 = j2' := Fin.ext (by omega)
          subst hj2e
          have hr12 : r1 = r2 := by
            have hv := congrArg Fin.val hsh
            rw [shift_val r1 j1.val (by omega), shift_val r2 j1.val (by omega)] at hv
            have := j1.isLt; ext; split_ifs at hv <;> omega
          subst hr12; rfl
        · intro ⟨⟨a, d⟩, j1⟩ hx
          simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hx
          let r : Fin (2 * m) := ⟨(a.val + 2 * m - j1) % (2 * m), Nat.mod_lt _ h2mpos⟩
          have hrv : r.val = if j1 ≤ a.val then a.val - j1 else a.val + 2 * m - j1 := mod_sub_eq a.val j1 a.isLt (by omega)
          have hsr1 : shift r j1 = a := by
            ext; rw [shift_val r j1 (by omega), hrv]
            split_ifs <;> omega
          have hsr2 : shift r (j1 + d) = shift a d := by
            rw [← hsr1]; ext; simp only [shift, Nat.mod_add_mod, add_assoc]
          refine ⟨⟨r, ⟨⟨j1, by omega⟩, ⟨j1 + d, by omega⟩⟩⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
            rw [hsr1, hsr2]; exact ⟨by omega, hx.1.2⟩
          · refine Sigma.ext ?_ (heq_of_eq rfl)
            refine Sigma.ext hsr1 (heq_of_eq (by dsimp; omega))
      rw [hdouble, Finset.mul_sum]
      refine Finset.sum_le_sum (fun a _ => ?_)
      -- For each a, if d ∈ [1, m) has adj (σ a) (σ (shift a d)), then every d' ∈ [d, m) also has adj!
      let S_a := (Finset.Ico 1 m).filter (fun d => G.Adj (σ a) (σ (shift a d)))
      have hsuf : ∀ d ∈ S_a, ∀ d', d ≤ d' → d' < m → d' ∈ S_a := by
        intro d hd d' hdd' hd'm
        simp only [S_a, Finset.mem_filter, Finset.mem_Ico] at hd ⊢
        refine ⟨⟨by omega, hd'm⟩, ?_⟩
        rw [vegaBorder_adj_iff hi hV (hWb _ (hσ_mem a)) (hWb _ (hσ_mem _))] at hd ⊢
        have hm := hcd_mono a ⟨d, hd.1.2⟩ ⟨d', hd'm⟩ hdd'
        have hlt := hcd_lt_2i a ⟨d', hd'm⟩
        dsimp [L] at hm hlt; omega
      have hS_sub : S_a ⊆ Finset.Ico (m - k a) m := by
        intro d hd
        rw [Finset.mem_Ico]
        have hd_mem := (Finset.mem_filter.mp hd).1
        rw [Finset.mem_Ico] at hd_mem
        refine ⟨?_, hd_mem.2⟩
        have hIco_sub : Finset.Ico d m ⊆ S_a := fun d' hd' => by
          rw [Finset.mem_Ico] at hd'; exact hsuf d hd d' hd'.1 hd'.2
        have hle := Finset.card_le_card hIco_sub
        rw [Nat.card_Ico] at hle
        change m - d ≤ k a at hle
        omega
      have hsum_le : ∑ d ∈ S_a, (m - d) ≤ ∑ d ∈ Finset.Ico (m - k a) m, (m - d) :=
        Finset.sum_le_sum_of_subset hS_sub
      have hIco_sum : 2 * ∑ d ∈ Finset.Ico (m - k a) m, (m - d) = k a * (k a + 1) := by
        have hka_le : k a ≤ m := by
          calc k a ≤ (Finset.Ico 1 m).card := Finset.card_filter_le _ _
            _ = m - 1 := Nat.card_Ico 1 m
            _ ≤ m := Nat.sub_le _ _
        have hbij : ∑ d ∈ Finset.Ico (m - k a) m, (m - d) = ∑ j ∈ Finset.range (k a), (j + 1) := by
          apply Finset.sum_bij (fun d _ => m - d - 1)
          · intro d hd; rw [Finset.mem_Ico] at hd; rw [Finset.mem_range]; omega
          · intro d1 hd1 d2 hd2 heq; rw [Finset.mem_Ico] at hd1 hd2; omega
          · intro j hj; rw [Finset.mem_range] at hj
            refine ⟨m - j - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro d hd; rw [Finset.mem_Ico] at hd; omega
        rw [hbij]
        clear hbij hka_le hsum_le hS_sub hsuf
        induction (k a) with
        | zero => simp
        | succ s ih =>
          rw [Finset.sum_range_succ, Nat.mul_add, ih]; ring
      linarith
    -- Bound 4: Combine Bounds 1, 2, 3!
    have hsum_sq : 16 * ∑ a : Fin (2 * m), k a * (k a + 1) ≤ (2 * m) * (3 * m * m) := by
      have hka_ub : ∀ a : Fin (2 * m), k a + 1 ≤ 2 * t - m := fun a => by
        have := hk_le a; omega
      have hstep : ∑ a : Fin (2 * m), k a * (k a + 1) ≤ (∑ a : Fin (2 * m), k a) * (2 * t - m) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum (fun a _ => Nat.mul_le_mul_left (k a) (hka_ub a))
      have hstep2 : (∑ a : Fin (2 * m), k a) * (2 * t - m) ≤ (m * t) * (2 * t - m) :=
        Nat.mul_le_mul_right _ hsum_k
      have halg : 16 * (m * t * (2 * t - m)) ≤ 6 * m * m * m := by
        have htm : m ≤ 2 * t := by omega
        have h1 : 16 * (t * (2 * t - m)) ≤ 6 * m * m := by
          zify [htm]; nlinarith
        nlinarith
      nlinarith
    -- Pigeonhole over r ∈ Fin (2 * m)
    have havg : ∃ r : Fin (2 * m), 16 * ((Q r ×ˢ Q r).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤ 3 * m * m := by
      by_contra hall
      push Not at hall
      have h1 : ∑ r : Fin (2 * m), (3 * m * m + 1) ≤
          ∑ r : Fin (2 * m), 16 * ((Q r ×ˢ Q r).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card :=
        Finset.sum_le_sum (fun r _ => hall r)
      rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, ← Finset.mul_sum] at h1
      nlinarith
    obtain ⟨r, hr⟩ := havg
    exact ⟨Q r, hQ_sub r, hQ_card r, by simpa [sq, mul_assoc] using hr⟩


-- ============================================================================
-- Part 3: Vega 11-class partition, degree counts, Propositions 4.4 & 4.5,
-- and main result (Lemma 5.1)
-- ============================================================================

lemma complete_border_aux {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (T Xj Yj Xk Yk Vx Vy : Finset (Fin n))
    (hdisj_TXj : Disjoint T Xj) (hdisj_TYj : Disjoint T Yj)
    (hdisj_TXk : Disjoint T Xk) (hdisj_TYk : Disjoint T Yk)
    (hdisj_TVx : Disjoint T Vx) (hdisj_TVy : Disjoint T Vy)
    (hdisj_XjYj : Disjoint Xj Yj) (hdisj_XjXk : Disjoint Xj Xk) (hdisj_XjYk : Disjoint Xj Yk)
    (hdisj_XjVx : Disjoint Xj Vx) (hdisj_XjVy : Disjoint Xj Vy)
    (hdisj_YjXk : Disjoint Yj Xk) (hdisj_YjYk : Disjoint Yj Yk)
    (hdisj_YjVx : Disjoint Yj Vx) (hdisj_YjVy : Disjoint Yj Vy)
    (hdisj_XkYk : Disjoint Xk Yk) (hdisj_XkVx : Disjoint Xk Vx) (hdisj_XkVy : Disjoint Xk Vy)
    (hdisj_YkVx : Disjoint Yk Vx) (hdisj_YkVy : Disjoint Yk Vy)
    (hdisj_VxVy : Disjoint Vx Vy)
    (hT_iso : ∀ u ∈ T, ∀ v ∈ T ∪ Xj ∪ Yj ∪ Xk ∪ Yk ∪ Vx ∪ Vy, ¬ G.Adj u v)
    (hC_edges : ∀ u ∈ Xj ∪ Yj ∪ Xk ∪ Yk ∪ Vx ∪ Vy, ∀ v ∈ Xj ∪ Yj ∪ Xk ∪ Yk ∪ Vx ∪ Vy,
      G.Adj u v →
        ((u ∈ Xj ∪ Vy ∧ v ∈ Yk ∪ Vx) ∨ (u ∈ Yk ∪ Vx ∧ v ∈ Xj ∪ Vy)) ∨
        ((u ∈ Xk ∪ Vy ∧ v ∈ Yj ∪ Vx) ∨ (u ∈ Yj ∪ Vx ∧ v ∈ Xk ∪ Vy)))
    (hT_le : T.card ≤ n / 2)
    (henough : n / 2 ≤ T.card + (Xj.card + Yj.card + Xk.card + Yk.card) + (Vx.card + Vy.card)) :
    let m := n / 2 - T.card
    let c := Xj.card + Yj.card + Xk.card + Yk.card
    (m ≤ c → ∃ S : Finset (Fin n), S.card = n / 2 ∧
      c * (c - 1) * ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤
        m * (m - 1) * (2 * (Xj.card * Yk.card + Xk.card * Yj.card))) ∧
    (c < m → ∃ S : Finset (Fin n), S.card = n / 2 ∧
      ∃ bx by_ : ℕ, bx + by_ = m - c ∧
        ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤
          2 * ((Xj.card + by_) * (Yk.card + bx) + (Xk.card + by_) * (Yj.card + bx))) := by
  intro m c
  let C := Xj ∪ Yj ∪ Xk ∪ Yk
  have hC_card : C.card = c := by
    simp only [C, c]
    rw [Finset.card_union_of_disjoint (by simp [Finset.disjoint_union_left, hdisj_XjYk, hdisj_YjYk, hdisj_XkYk])]
    rw [Finset.card_union_of_disjoint (by simp [Finset.disjoint_union_left, hdisj_XjXk, hdisj_YjXk])]
    rw [Finset.card_union_of_disjoint hdisj_XjYj]
  have hTC : Disjoint T C := by
    simp only [C, Finset.disjoint_union_right]; exact ⟨⟨⟨hdisj_TXj, hdisj_TYj⟩, hdisj_TXk⟩, hdisj_TYk⟩
  have hCVxy : Disjoint C (Vx ∪ Vy) := by
    simp only [C, Finset.disjoint_union_left, Finset.disjoint_union_right]
    exact ⟨⟨⟨⟨hdisj_XjVx, hdisj_YjVx⟩, hdisj_XkVx⟩, hdisj_YkVx⟩, ⟨⟨⟨hdisj_XjVy, hdisj_YjVy⟩, hdisj_XkVy⟩, hdisj_YkVy⟩⟩
  have hTVxy : Disjoint T (Vx ∪ Vy) := Finset.disjoint_union_right.mpr ⟨hdisj_TVx, hdisj_TVy⟩
  have hVxy_card : (Vx ∪ Vy).card = Vx.card + Vy.card := Finset.card_union_of_disjoint hdisj_VxVy
  -- Helper: bound ordered edges of any subset B ⊆ C ∪ (Vx ∪ Vy)
  have hT_add_ord : ∀ A : Finset (Fin n), A ⊆ C ∪ Vx ∪ Vy →
      (((T ∪ A) ×ˢ (T ∪ A)).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card =
      ((A ×ˢ A).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card := by
    intro A hA
    congr 1; ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]
    constructor
    · rintro ⟨⟨hu, hv⟩, hadj⟩
      have hu_in : u ∈ T ∪ Xj ∪ Yj ∪ Xk ∪ Yk ∪ Vx ∪ Vy := by
        rcases hu with h | h
        · simp [h]
        · have := hA h; simp only [C, Finset.mem_union] at this ⊢; tauto
      have hv_in : v ∈ T ∪ Xj ∪ Yj ∪ Xk ∪ Yk ∪ Vx ∪ Vy := by
        rcases hv with h | h
        · simp [h]
        · have := hA h; simp only [C, Finset.mem_union] at this ⊢; tauto
      rcases hu with huT | huA
      · exact False.elim (hT_iso u huT v hv_in hadj)
      · rcases hv with hvT | hvA
        · exact False.elim (hT_iso v hvT u hu_in hadj.symm)
        · exact ⟨⟨huA, hvA⟩, hadj⟩
    · rintro ⟨⟨huA, hvA⟩, hadj⟩
      exact ⟨⟨Or.inr huA, Or.inr hvA⟩, hadj⟩
  constructor
  · intro hmc
    have hC_ord : ((C ×ˢ C).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤
        2 * (Xj.card * Yk.card + Xk.card * Yj.card) := by
      have hsub : (C ×ˢ C).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2) ⊆
          (Xj ×ˢ Yk) ∪ (Yk ×ˢ Xj) ∪ (Xk ×ˢ Yj) ∪ (Yj ×ˢ Xk) := by
        intro ⟨u, v⟩ hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        have hu_in : u ∈ Xj ∪ Yj ∪ Xk ∪ Yk ∪ Vx ∪ Vy := by
          have := hp.1.1; simp only [C, Finset.mem_union] at this ⊢; tauto
        have hv_in : v ∈ Xj ∪ Yj ∪ Xk ∪ Yk ∪ Vx ∪ Vy := by
          have := hp.1.2; simp only [C, Finset.mem_union] at this ⊢; tauto
        have hce := hC_edges u hu_in v hv_in hp.2
        have hu_nvx : u ∉ Vx := fun h => Finset.disjoint_left.mp hCVxy hp.1.1 (Finset.mem_union_left _ h)
        have hu_nvy : u ∉ Vy := fun h => Finset.disjoint_left.mp hCVxy hp.1.1 (Finset.mem_union_right _ h)
        have hv_nvx : v ∉ Vx := fun h => Finset.disjoint_left.mp hCVxy hp.1.2 (Finset.mem_union_left _ h)
        have hv_nvy : v ∉ Vy := fun h => Finset.disjoint_left.mp hCVxy hp.1.2 (Finset.mem_union_right _ h)
        simp only [Finset.mem_union, Finset.mem_product] at hce ⊢
        tauto
      calc ((C ×ˢ C).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card
          ≤ ((Xj ×ˢ Yk) ∪ (Yk ×ˢ Xj) ∪ (Xk ×ˢ Yj) ∪ (Yj ×ˢ Xk)).card := Finset.card_le_card hsub
        _ ≤ ((Xj ×ˢ Yk) ∪ (Yk ×ˢ Xj) ∪ (Xk ×ˢ Yj)).card + (Yj ×ˢ Xk).card := Finset.card_union_le _ _
        _ ≤ ((Xj ×ˢ Yk) ∪ (Yk ×ˢ Xj)).card + (Xk ×ˢ Yj).card + (Yj ×ˢ Xk).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ (Xj ×ˢ Yk).card + (Yk ×ˢ Xj).card + (Xk ×ˢ Yj).card + (Yj ×ˢ Xk).card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
        _ = 2 * (Xj.card * Yk.card + Xk.card * Yj.card) := by simp only [Finset.card_product]; ring
    obtain ⟨A, hAC, hAcard, hAord⟩ := exists_subset_ordered_edges_le G C m (by rw [hC_card]; exact hmc)
    refine ⟨T ∪ A, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hAC hTC), hAcard]; omega
    · rw [hT_add_ord A (fun u hu => Finset.mem_union_left _ (Finset.mem_union_left _ (hAC hu)))]
      rw [hC_card] at hAord
      have hAord' : c * (c - 1) * ((A ×ˢ A).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤
          m * (m - 1) * ((C ×ˢ C).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card := by
        convert hAord
      exact le_trans hAord' (Nat.mul_le_mul_left _ hC_ord)
  · intro hcm
    obtain ⟨B, hBVxy, hBcard⟩ := Finset.exists_subset_card_eq (s := Vx ∪ Vy) (n := m - c) (by rw [hVxy_card]; omega)
    let Bx := B ∩ Vx
    let By := B ∩ Vy
    have hB_eq : B = Bx ∪ By := by
      ext u; simp only [Bx, By, Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hu; rcases Finset.mem_union.mp (hBVxy hu) with hx | hy
        · exact Or.inl ⟨hu, hx⟩
        · exact Or.inr ⟨hu, hy⟩
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    have hBxy_disj : Disjoint Bx By := Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_VxVy
    have hBsum : Bx.card + By.card = m - c := by rw [← Finset.card_union_of_disjoint hBxy_disj, ← hB_eq, hBcard]
    have hCB_disj : Disjoint C B := Finset.disjoint_of_subset_right hBVxy hCVxy
    have hTCB_disj : Disjoint T (C ∪ B) := Finset.disjoint_union_right.mpr ⟨hTC, Finset.disjoint_of_subset_right hBVxy hTVxy⟩
    refine ⟨T ∪ (C ∪ B), ?_, Bx.card, By.card, hBsum, ?_⟩
    · rw [Finset.card_union_of_disjoint hTCB_disj, Finset.card_union_of_disjoint hCB_disj, hC_card, hBcard]; omega
    · rw [hT_add_ord (C ∪ B) (fun u hu => by
        rcases Finset.mem_union.mp hu with hC | hB
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hC)
        · rcases Finset.mem_union.mp (hBVxy hB) with hx | hy
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
          · exact Finset.mem_union_right _ hy)]
      have hsub : ((C ∪ B) ×ˢ (C ∪ B)).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2) ⊆
          ((Xj ∪ By) ×ˢ (Yk ∪ Bx)) ∪ ((Yk ∪ Bx) ×ˢ (Xj ∪ By)) ∪
          ((Xk ∪ By) ×ˢ (Yj ∪ Bx)) ∪ ((Yj ∪ Bx) ×ˢ (Xk ∪ By)) := by
        intro ⟨u, v⟩ hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        have hu_in : u ∈ Xj ∪ Yj ∪ Xk ∪ Yk ∪ Vx ∪ Vy := by
          rcases Finset.mem_union.mp hp.1.1 with hC | hB
          · simp only [C, Finset.mem_union] at hC ⊢; tauto
          · have := hBVxy hB; simp only [Finset.mem_union] at this ⊢; tauto
        have hv_in : v ∈ Xj ∪ Yj ∪ Xk ∪ Yk ∪ Vx ∪ Vy := by
          rcases Finset.mem_union.mp hp.1.2 with hC | hB
          · simp only [C, Finset.mem_union] at hC ⊢; tauto
          · have := hBVxy hB; simp only [Finset.mem_union] at this ⊢; tauto
        have hce := hC_edges u hu_in v hv_in hp.2
        have hu_vx : u ∈ Vx → u ∈ Bx := fun hx => by
          rcases Finset.mem_union.mp hp.1.1 with hC | hB
          · exact False.elim (Finset.disjoint_left.mp hCVxy hC (Finset.mem_union_left _ hx))
          · exact Finset.mem_inter.mpr ⟨hB, hx⟩
        have hu_vy : u ∈ Vy → u ∈ By := fun hy => by
          rcases Finset.mem_union.mp hp.1.1 with hC | hB
          · exact False.elim (Finset.disjoint_left.mp hCVxy hC (Finset.mem_union_right _ hy))
          · exact Finset.mem_inter.mpr ⟨hB, hy⟩
        have hv_vx : v ∈ Vx → v ∈ Bx := fun hx => by
          rcases Finset.mem_union.mp hp.1.2 with hC | hB
          · exact False.elim (Finset.disjoint_left.mp hCVxy hC (Finset.mem_union_left _ hx))
          · exact Finset.mem_inter.mpr ⟨hB, hx⟩
        have hv_vy : v ∈ Vy → v ∈ By := fun hy => by
          rcases Finset.mem_union.mp hp.1.2 with hC | hB
          · exact False.elim (Finset.disjoint_left.mp hCVxy hC (Finset.mem_union_right _ hy))
          · exact Finset.mem_inter.mpr ⟨hB, hy⟩
        simp only [Finset.mem_union, Finset.mem_product] at hce ⊢
        rcases hce with (⟨hu, hv⟩ | ⟨hu, hv⟩) | (⟨hu, hv⟩ | ⟨hu, hv⟩)
        · exact Or.inl (Or.inl (Or.inl ⟨hu.imp_right hu_vy, hv.imp_right hv_vx⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hu.imp_right hu_vx, hv.imp_right hv_vy⟩))
        · exact Or.inl (Or.inr ⟨hu.imp_right hu_vy, hv.imp_right hv_vx⟩)
        · exact Or.inr ⟨hu.imp_right hu_vx, hv.imp_right hv_vy⟩
      have h1 : (Xj ∪ By).card ≤ Xj.card + By.card := Finset.card_union_le _ _
      have h2 : (Yk ∪ Bx).card ≤ Yk.card + Bx.card := Finset.card_union_le _ _
      have h3 : (Xk ∪ By).card ≤ Xk.card + By.card := Finset.card_union_le _ _
      have h4 : (Yj ∪ Bx).card ≤ Yj.card + Bx.card := Finset.card_union_le _ _
      calc (((C ∪ B) ×ˢ (C ∪ B)).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card
          ≤ (((Xj ∪ By) ×ˢ (Yk ∪ Bx)) ∪ ((Yk ∪ Bx) ×ˢ (Xj ∪ By)) ∪
             ((Xk ∪ By) ×ˢ (Yj ∪ Bx)) ∪ ((Yj ∪ Bx) ×ˢ (Xk ∪ By))).card := Finset.card_le_card hsub
        _ ≤ (((Xj ∪ By) ×ˢ (Yk ∪ Bx)) ∪ ((Yk ∪ Bx) ×ˢ (Xj ∪ By)) ∪
             ((Xk ∪ By) ×ˢ (Yj ∪ Bx))).card + ((Yj ∪ Bx) ×ˢ (Xk ∪ By)).card := Finset.card_union_le _ _
        _ ≤ (((Xj ∪ By) ×ˢ (Yk ∪ Bx)) ∪ ((Yk ∪ Bx) ×ˢ (Xj ∪ By))).card +
             ((Xk ∪ By) ×ˢ (Yj ∪ Bx)).card + ((Yj ∪ Bx) ×ˢ (Xk ∪ By)).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ ((Xj ∪ By) ×ˢ (Yk ∪ Bx)).card + ((Yk ∪ Bx) ×ˢ (Xj ∪ By)).card +
             ((Xk ∪ By) ×ˢ (Yj ∪ Bx)).card + ((Yj ∪ Bx) ×ˢ (Xk ∪ By)).card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
        _ = 2 * ((Xj ∪ By).card * (Yk ∪ Bx).card + (Xk ∪ By).card * (Yj ∪ Bx).card) := by
            simp only [Finset.card_product]; ring
        _ ≤ 2 * ((Xj.card + By.card) * (Yk.card + Bx.card) + (Xk.card + By.card) * (Yj.card + Bx.card)) :=
            Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.mul_le_mul h1 h2) (Nat.mul_le_mul h3 h4))

lemma prop45_side {n i : ℕ} (hi : 2 ≤ i) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {dY dR : Bool} {f : Fin n → VegaVertex i} (hV : VegaBlowup G dY dR f)
    (Side VΓ : Finset (Fin n)) (M : ℕ)
    (hdisj : Disjoint Side VΓ)
    (hVΓ_b : ∀ u ∈ VΓ, isBorder (f u))
    (hSide_ind : ∀ u ∈ Side, ∀ v ∈ Side, ¬ G.Adj u v)
    (hSide_big : n - VΓ.card ≤ 2 * Side.card)
    (hdeg_side : ∀ u ∈ VΓ, (Side.filter (fun s => G.Adj u s)).card ≤ M)
    (hsparse : ∀ W ⊆ VΓ, W.card = 2 * (n / 2 - Side.card) →
      ∃ Q ⊆ W, Q.card = n / 2 - Side.card ∧
        25 * (((Q ×ˢ Q).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card + 2 * (n / 2 - Side.card) * M) ≤ n ^ 2) :
    HasSparseHalf G := by
  by_cases hbig : n / 2 ≤ Side.card
  · obtain ⟨S, hSS, hScard⟩ := Finset.exists_subset_card_eq hbig
    refine hasSparseHalf_of_ordered G S hScard ?_
    have h0 : ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨u, v⟩ hp hadj
      rw [Finset.mem_product] at hp
      exact hSide_ind u (hSS hp.1) v (hSS hp.2) hadj
    convert (show 25 * ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤ n ^ 2 by rw [h0]; omega)
  · push Not at hbig
    let m := n / 2 - Side.card
    have h2m : 2 * m ≤ VΓ.card := by omega
    obtain ⟨W, hWVΓ, hWcard⟩ := Finset.exists_subset_card_eq h2m
    obtain ⟨Q, hQW, hQcard, hQbound⟩ := hsparse W hWVΓ hWcard
    have hQVΓ : Q ⊆ VΓ := Finset.Subset.trans hQW hWVΓ
    have hSQ_disj : Disjoint Side Q := Finset.disjoint_of_subset_right hQVΓ hdisj
    refine hasSparseHalf_of_ordered G (Side ∪ Q) (by rw [Finset.card_union_of_disjoint hSQ_disj, hQcard]; omega) ?_
    have hord_le : (((Side ∪ Q) ×ˢ (Side ∪ Q)).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤
        ((Q ×ˢ Q).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card + 2 * m * M := by
      let EQ := (Q ×ˢ Q).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)
      let EQS := (Q ×ˢ Side).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)
      let ESQ := (Side ×ˢ Q).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)
      have hsub : ((Side ∪ Q) ×ˢ (Side ∪ Q)).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2) ⊆ EQ ∪ EQS ∪ ESQ := by
        intro ⟨u, v⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, EQ, EQS, ESQ] at hp ⊢
        rcases hp with ⟨⟨hu | hu, hv | hv⟩, hadj⟩
        · exact False.elim (hSide_ind u hu v hv hadj)
        · right; exact ⟨⟨hu, hv⟩, hadj⟩
        · left; right; exact ⟨⟨hu, hv⟩, hadj⟩
        · left; left; exact ⟨⟨hu, hv⟩, hadj⟩
      have hESQ_eq : ESQ.card = EQS.card := by
        apply Finset.card_bij (fun p _ => (p.2, p.1))
        · intro ⟨u, v⟩ hp; simp only [ESQ, EQS, Finset.mem_filter, Finset.mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
        · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
        · intro ⟨u, v⟩ hp; simp only [EQS, ESQ, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨(v, u), ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩, rfl⟩
      have hEQS_le : EQS.card ≤ m * M := by
        have h1 : EQS.card = ∑ q ∈ Q, (Side.filter (fun s => G.Adj q s)).card := by
          rw [← Finset.card_sigma]
          apply Finset.card_bij (fun p _ => ⟨p.1, p.2⟩)
          · intro ⟨u, v⟩ hp; simp only [EQS, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at hp ⊢; exact ⟨hp.1.1, hp.1.2, hp.2⟩
          · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h; simp only [Sigma.mk.injEq, heq_eq_eq] at h; exact Prod.ext h.1 h.2
          · intro ⟨u, v⟩ h; simp only [Finset.mem_sigma, Finset.mem_filter] at h
            exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1, h.2.1⟩, h.2.2⟩, rfl⟩
        rw [h1]
        calc ∑ q ∈ Q, (Side.filter (fun s => G.Adj q s)).card
            ≤ ∑ _q ∈ Q, M := Finset.sum_le_sum (fun q hq => hdeg_side q (hQVΓ hq))
          _ = Q.card * M := by simp
          _ = m * M := by rw [hQcard]
      calc (((Side ∪ Q) ×ˢ (Side ∪ Q)).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card
          ≤ (EQ ∪ EQS ∪ ESQ).card := Finset.card_le_card hsub
        _ ≤ (EQ ∪ EQS).card + ESQ.card := Finset.card_union_le _ _
        _ ≤ EQ.card + EQS.card + ESQ.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ EQ.card + 2 * m * M := by rw [Nat.mul_assoc]; omega
    convert le_trans (Nat.mul_le_mul_left 25 hord_le) hQbound

def vCls {i : ℕ} : VegaVertex i → Fin 11
  | .red _ => 0
  | .blue _ => 1
  | .green _ => 2
  | .cycleX .red => 3
  | .cycleX .blue => 4
  | .cycleX .green => 5
  | .cycleY .red => 6
  | .cycleY .blue => 7
  | .cycleY .green => 8
  | .apexX => 9
  | .apexY => 10

def vSet {n i : ℕ} (f : Fin n → VegaVertex i) (k : Fin 11) : Finset (Fin n) :=
  Finset.univ.filter (fun u => vCls (f u) = k)

lemma mem_vSet {n i : ℕ} {f : Fin n → VegaVertex i} {k : Fin 11} {u : Fin n} :
    u ∈ vSet f k ↔ vCls (f u) = k := by
  simp [vSet]

lemma vSet_disjoint {n i : ℕ} (f : Fin n → VegaVertex i) {a b : Fin 11} (h : a ≠ b) :
    Disjoint (vSet f a) (vSet f b) := by
  rw [Finset.disjoint_left]; intro u ha hb
  simp only [vSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact h (ha.symm.trans hb)

lemma vSet_part {n i : ℕ} (f : Fin n → VegaVertex i) :
    (vSet f 0).card + (vSet f 1).card + (vSet f 2).card + (vSet f 3).card +
    (vSet f 4).card + (vSet f 5).card + (vSet f 6).card + (vSet f 7).card +
    (vSet f 8).card + (vSet f 9).card + (vSet f 10).card = n := by
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun u : Fin n => vCls (f u))
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_fin] at hfib
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one] at hfib
  dsimp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at hfib
  change n = (vSet f 0).card + ((vSet f 1).card + ((vSet f 2).card + ((vSet f 3).card +
    ((vSet f 4).card + ((vSet f 5).card + ((vSet f 6).card + ((vSet f 7).card +
    ((vSet f 8).card + ((vSet f 9).card + (vSet f 10).card))))))))) at hfib
  omega

lemma vSet_card_VΓ {n i : ℕ} (f : Fin n → VegaVertex i) :
    (vSet f 0 ∪ vSet f 1 ∪ vSet f 2).card = (vSet f 0).card + (vSet f 1).card + (vSet f 2).card := by
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨vSet_disjoint f (by decide), vSet_disjoint f (by decide)⟩),
      Finset.card_union_of_disjoint (vSet_disjoint f (by decide))]

lemma vSet_card_NX {n i : ℕ} (f : Fin n → VegaVertex i) :
    (vSet f 3 ∪ vSet f 4 ∪ vSet f 5 ∪ vSet f 10).card =
      (vSet f 3).card + (vSet f 4).card + (vSet f 5).card + (vSet f 10).card := by
  rw [Finset.card_union_of_disjoint (by
        simp only [Finset.disjoint_union_left]
        exact ⟨⟨vSet_disjoint f (by decide), vSet_disjoint f (by decide)⟩, vSet_disjoint f (by decide)⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨vSet_disjoint f (by decide), vSet_disjoint f (by decide)⟩),
      Finset.card_union_of_disjoint (vSet_disjoint f (by decide))]

lemma vSet_card_NY {n i : ℕ} (f : Fin n → VegaVertex i) :
    (vSet f 6 ∪ vSet f 7 ∪ vSet f 8 ∪ vSet f 9).card =
      (vSet f 6).card + (vSet f 7).card + (vSet f 8).card + (vSet f 9).card := by
  rw [Finset.card_union_of_disjoint (by
        simp only [Finset.disjoint_union_left]
        exact ⟨⟨vSet_disjoint f (by decide), vSet_disjoint f (by decide)⟩, vSet_disjoint f (by decide)⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨vSet_disjoint f (by decide), vSet_disjoint f (by decide)⟩),
      Finset.card_union_of_disjoint (vSet_disjoint f (by decide))]

open Classical in
lemma vega_deg_of {n i : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {dY dR : Bool} {f : Fin n → VegaVertex i} (hV : VegaBlowup G dY dR f)
    (hdeg : OneThirdMinimumDegree G) (v : VegaVertex i) (hv : VegaAllowed dY dR v) :
    n < 3 * (Finset.univ.filter (fun w : Fin n => VegaForward v (f w) ∨ VegaForward (f w) v)).card := by
  classical
  obtain ⟨u, hu⟩ := hV.2.1 v hv
  have hdu := hdeg u
  rw [neighborSet_ncard_eq] at hdu
  have heq : Finset.univ.filter (G.Adj u) =
      Finset.univ.filter (fun w : Fin n => VegaForward v (f w) ∨ VegaForward (f w) v) := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hV.2.2 u w, hu]
    exact ⟨fun h => h.2.2, fun h => ⟨hv, hV.1 w, h⟩⟩
  rw [← heq]; convert hdu

lemma vega_deg_single {n i : ℕ} (hi : 2 ≤ i) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {dY dR : Bool} {f : Fin n → VegaVertex i} (hV : VegaBlowup G dY dR f)
    (hdeg : OneThirdMinimumDegree G) :
    n < 3 * ((vSet f 0).card + (vSet f 7).card + (vSet f 8).card + (vSet f 9).card) ∧
    n < 3 * ((vSet f 1).card + (vSet f 6).card + (vSet f 8).card + (vSet f 9).card) ∧
    n < 3 * ((vSet f 2).card + (vSet f 6).card + (vSet f 7).card + (vSet f 9).card) ∧
    n < 3 * ((vSet f 0).card + (vSet f 4).card + (vSet f 5).card + (vSet f 10).card) ∧
    n < 3 * ((vSet f 1).card + (vSet f 3).card + (vSet f 5).card + (vSet f 10).card) ∧
    n < 3 * ((vSet f 2).card + (vSet f 3).card + (vSet f 4).card + (vSet f 10).card) ∧
    n < 3 * ((vSet f 3).card + (vSet f 4).card + (vSet f 5).card + (vSet f 10).card) ∧
    n < 3 * ((vSet f 0).card + (vSet f 4).card + (vSet f 7).card) := by
  classical
  have hcard4 : ∀ a b c d : Fin 11, (vSet f a ∪ vSet f b ∪ vSet f c ∪ vSet f d).card ≤
      (vSet f a).card + (vSet f b).card + (vSet f c).card + (vSet f d).card := fun a b c d => by
    calc (vSet f a ∪ vSet f b ∪ vSet f c ∪ vSet f d).card
        ≤ (vSet f a ∪ vSet f b ∪ vSet f c).card + (vSet f d).card := Finset.card_union_le _ _
      _ ≤ (vSet f a ∪ vSet f b).card + (vSet f c).card + (vSet f d).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (vSet f a).card + (vSet f b).card + (vSet f c).card + (vSet f d).card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := vega_deg_of hV hdeg (.cycleX .red) trivial
    have hsub : Finset.univ.filter (fun w : Fin n => VegaForward (.cycleX .red) (f w) ∨ VegaForward (f w) (.cycleX .red)) ⊆
        vSet f 0 ∪ vSet f 7 ∪ vSet f 8 ∪ vSet f 9 := by
      intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      cases hfw : f w with
      | red _ => simp [mem_vSet, vCls, hfw]
      | apexX => simp [mem_vSet, vCls, hfw]
      | cycleY c => cases c <;> simp [VegaForward, hfw] at hw <;> simp [mem_vSet, vCls, hfw]
      | blue _ | green _ | apexY => simp [VegaForward, hfw] at hw
      | cycleX c => cases c <;> simp [VegaForward, hfw] at hw
    have := Finset.card_le_card hsub; have := hcard4 0 7 8 9; omega
  · have h1 := vega_deg_of hV hdeg (.cycleX .blue) trivial
    have hsub : Finset.univ.filter (fun w : Fin n => VegaForward (.cycleX .blue) (f w) ∨ VegaForward (f w) (.cycleX .blue)) ⊆
        vSet f 1 ∪ vSet f 6 ∪ vSet f 8 ∪ vSet f 9 := by
      intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      cases hfw : f w with
      | blue _ => simp [mem_vSet, vCls, hfw]
      | apexX => simp [mem_vSet, vCls, hfw]
      | cycleY c => cases c <;> simp [VegaForward, hfw] at hw <;> simp [mem_vSet, vCls, hfw]
      | red _ | green _ | apexY => simp [VegaForward, hfw] at hw
      | cycleX c => cases c <;> simp [VegaForward, hfw] at hw
    have := Finset.card_le_card hsub; have := hcard4 1 6 8 9; omega
  · have h1 := vega_deg_of hV hdeg (.cycleX .green) trivial
    have hsub : Finset.univ.filter (fun w : Fin n => VegaForward (.cycleX .green) (f w) ∨ VegaForward (f w) (.cycleX .green)) ⊆
        vSet f 2 ∪ vSet f 6 ∪ vSet f 7 ∪ vSet f 9 := by
      intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      cases hfw : f w with
      | green _ => simp [mem_vSet, vCls, hfw]
      | apexX => simp [mem_vSet, vCls, hfw]
      | cycleY c => cases c <;> simp [VegaForward, hfw] at hw <;> simp [mem_vSet, vCls, hfw]
      | red _ | blue _ | apexY => simp [VegaForward, hfw] at hw
      | cycleX c => cases c <;> simp [VegaForward, hfw] at hw
    have := Finset.card_le_card hsub; have := hcard4 2 6 7 9; omega
  · have h1 := vega_deg_of hV hdeg (.cycleY .red) trivial
    have hsub : Finset.univ.filter (fun w : Fin n => VegaForward (.cycleY .red) (f w) ∨ VegaForward (f w) (.cycleY .red)) ⊆
        vSet f 0 ∪ vSet f 4 ∪ vSet f 5 ∪ vSet f 10 := by
      intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      cases hfw : f w with
      | red _ => simp [mem_vSet, vCls, hfw]
      | apexY => simp [mem_vSet, vCls, hfw]
      | cycleX c => cases c <;> simp [VegaForward, hfw] at hw <;> simp [mem_vSet, vCls, hfw]
      | blue _ | green _ | apexX => simp [VegaForward, hfw] at hw
      | cycleY c => cases c <;> simp [VegaForward, hfw] at hw
    have := Finset.card_le_card hsub; have := hcard4 0 4 5 10; omega
  · have h1 := vega_deg_of hV hdeg (.cycleY .blue) trivial
    have hsub : Finset.univ.filter (fun w : Fin n => VegaForward (.cycleY .blue) (f w) ∨ VegaForward (f w) (.cycleY .blue)) ⊆
        vSet f 1 ∪ vSet f 3 ∪ vSet f 5 ∪ vSet f 10 := by
      intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      cases hfw : f w with
      | blue _ => simp [mem_vSet, vCls, hfw]
      | apexY => simp [mem_vSet, vCls, hfw]
      | cycleX c => cases c <;> simp [VegaForward, hfw] at hw <;> simp [mem_vSet, vCls, hfw]
      | red _ | green _ | apexX => simp [VegaForward, hfw] at hw
      | cycleY c => cases c <;> simp [VegaForward, hfw] at hw
    have := Finset.card_le_card hsub; have := hcard4 1 3 5 10; omega
  · have h1 := vega_deg_of hV hdeg (.cycleY .green) trivial
    have hsub : Finset.univ.filter (fun w : Fin n => VegaForward (.cycleY .green) (f w) ∨ VegaForward (f w) (.cycleY .green)) ⊆
        vSet f 2 ∪ vSet f 3 ∪ vSet f 4 ∪ vSet f 10 := by
      intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      cases hfw : f w with
      | green _ => simp [mem_vSet, vCls, hfw]
      | apexY => simp [mem_vSet, vCls, hfw]
      | cycleX c => cases c <;> simp [VegaForward, hfw] at hw <;> simp [mem_vSet, vCls, hfw]
      | red _ | blue _ | apexX => simp [VegaForward, hfw] at hw
      | cycleY c => cases c <;> simp [VegaForward, hfw] at hw
    have := Finset.card_le_card hsub; have := hcard4 2 3 4 10; omega
  · have h1 := vega_deg_of hV hdeg .apexX trivial
    have hsub : Finset.univ.filter (fun w : Fin n => VegaForward .apexX (f w) ∨ VegaForward (f w) .apexX) ⊆
        vSet f 3 ∪ vSet f 4 ∪ vSet f 5 ∪ vSet f 10 := by
      intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      cases hfw : f w with
      | cycleX c => cases c <;> simp [mem_vSet, vCls, hfw]
      | apexY => simp [mem_vSet, vCls, hfw]
      | red _ | blue _ | green _ | cycleY _ | apexX => simp [VegaForward, hfw] at hw
    have := Finset.card_le_card hsub; have := hcard4 3 4 5 10; omega
  · have h1 := vega_deg_of hV hdeg (.blue ⟨i - 1, by omega⟩) trivial
    have hsub : Finset.univ.filter (fun w : Fin n => VegaForward (.blue ⟨i - 1, by omega⟩) (f w) ∨ VegaForward (f w) (.blue ⟨i - 1, by omega⟩)) ⊆
        vSet f 0 ∪ vSet f 4 ∪ vSet f 7 := by
      intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      cases hfw : f w with
      | red _ => simp [mem_vSet, vCls, hfw]
      | green l => simp [VegaForward, hfw] at hw; have := l.isLt; omega
      | cycleX c => cases c <;> simp [VegaForward, hfw] at hw <;> simp [mem_vSet, vCls, hfw]
      | cycleY c => cases c <;> simp [VegaForward, hfw] at hw <;> simp [mem_vSet, vCls, hfw]
      | blue _ | apexX | apexY => simp [VegaForward, hfw] at hw
    have hle := Finset.card_le_card hsub
    have hu : (vSet f 0 ∪ vSet f 4 ∪ vSet f 7).card ≤ (vSet f 0).card + (vSet f 4).card + (vSet f 7).card :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    omega

lemma vega_deg_pairs {n i : ℕ} (hi : 2 ≤ i) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {dY dR : Bool} {f : Fin n → VegaVertex i} (hV : VegaBlowup G dY dR f)
    (hdeg : OneThirdMinimumDegree G) :
    2 * n < 3 * ((vSet f 0).card + (vSet f 1).card + (vSet f 2).card + (vSet f 4).card + (vSet f 7).card + (vSet f 5).card + (vSet f 8).card) ∧
    2 * n < 3 * ((vSet f 0).card + (vSet f 1).card + (vSet f 2).card + (vSet f 3).card + (vSet f 6).card + (vSet f 5).card + (vSet f 8).card) := by
  classical
  let VΓ := vSet f 0 ∪ vSet f 1 ∪ vSet f 2
  have hVΓ := vSet_card_VΓ f
  constructor
  · have hb0 := vega_deg_of hV hdeg (.blue ⟨0, by omega⟩) trivial
    have hg0 := vega_deg_of hV hdeg (.green ⟨0, by omega⟩) trivial
    let Nb0 := Finset.univ.filter (fun w : Fin n => VegaForward (.blue ⟨0, by omega⟩) (f w) ∨ VegaForward (f w) (.blue ⟨0, by omega⟩))
    let Ng0 := Finset.univ.filter (fun w : Fin n => VegaForward (.green ⟨0, by omega⟩) (f w) ∨ VegaForward (f w) (.green ⟨0, by omega⟩))
    have hdisj : Disjoint Nb0 Ng0 := by
      rw [Finset.disjoint_left]; intro w h1 h2
      simp only [Nb0, Ng0, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      cases hfw : f w with
      | red j => simp [VegaForward, hfw] at h1 h2; omega
      | blue _ => simp [VegaForward, hfw] at h1
      | green _ => simp [VegaForward, hfw] at h2
      | cycleX c => cases c <;> simp [VegaForward, hfw] at h1 h2
      | cycleY c => cases c <;> simp [VegaForward, hfw] at h1 h2
      | apexX | apexY => simp [VegaForward, hfw] at h1
    have hsub : Nb0 ∪ Ng0 ⊆ VΓ ∪ vSet f 4 ∪ vSet f 7 ∪ vSet f 5 ∪ vSet f 8 := by
      intro w hw; simp only [Nb0, Ng0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      cases hfw : f w with
      | red _ => simp [VΓ, mem_vSet, vCls, hfw]
      | blue _ => simp [VΓ, mem_vSet, vCls, hfw]
      | green _ => simp [VΓ, mem_vSet, vCls, hfw]
      | cycleX c => cases c <;> simp [VegaForward, hfw] at hw <;> simp [mem_vSet, vCls, hfw]
      | cycleY c => cases c <;> simp [VegaForward, hfw] at hw <;> simp [mem_vSet, vCls, hfw]
      | apexX | apexY => simp [VegaForward, hfw] at hw
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hle
    dsimp only [VΓ, Nb0, Ng0] at hle
    have hu : (VΓ ∪ vSet f 4 ∪ vSet f 7 ∪ vSet f 5 ∪ vSet f 8).card ≤
        VΓ.card + (vSet f 4).card + (vSet f 7).card + (vSet f 5).card + (vSet f 8).card := by
      calc (VΓ ∪ vSet f 4 ∪ vSet f 7 ∪ vSet f 5 ∪ vSet f 8).card
          ≤ (VΓ ∪ vSet f 4 ∪ vSet f 7 ∪ vSet f 5).card + (vSet f 8).card := Finset.card_union_le _ _
        _ ≤ (VΓ ∪ vSet f 4 ∪ vSet f 7).card + (vSet f 5).card + (vSet f 8).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ (VΓ ∪ vSet f 4).card + (vSet f 7).card + (vSet f 5).card + (vSet f 8).card := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
        _ ≤ VΓ.card + (vSet f 4).card + (vSet f 7).card + (vSet f 5).card + (vSet f 8).card := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _
    dsimp only [VΓ] at hu; omega
  · have hri := vega_deg_of hV hdeg (.red ⟨i - 1, by omega⟩) (Or.inr (by dsimp; omega))
    have hg0 := vega_deg_of hV hdeg (.green ⟨0, by omega⟩) trivial
    let Nri := Finset.univ.filter (fun w : Fin n => VegaForward (.red ⟨i - 1, by omega⟩) (f w) ∨ VegaForward (f w) (.red ⟨i - 1, by omega⟩))
    let Ng0 := Finset.univ.filter (fun w : Fin n => VegaForward (.green ⟨0, by omega⟩) (f w) ∨ VegaForward (f w) (.green ⟨0, by omega⟩))
    have hdisj : Disjoint Nri Ng0 := by
      rw [Finset.disjoint_left]; intro w h1 h2
      simp only [Nri, Ng0, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      cases hfw : f w with
      | red _ => simp [VegaForward, hfw] at h1
      | blue b => simp [VegaForward, hfw] at h1 h2; omega
      | green _ => simp [VegaForward, hfw] at h2
      | cycleX c => cases c <;> simp [VegaForward, hfw] at h1 h2
      | cycleY c => cases c <;> simp [VegaForward, hfw] at h1 h2
      | apexX | apexY => simp [VegaForward, hfw] at h1
    have hsub : Nri ∪ Ng0 ⊆ VΓ ∪ vSet f 3 ∪ vSet f 6 ∪ vSet f 5 ∪ vSet f 8 := by
      intro w hw; simp only [Nri, Ng0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      cases hfw : f w with
      | red _ => simp [VΓ, mem_vSet, vCls, hfw]
      | blue _ => simp [VΓ, mem_vSet, vCls, hfw]
      | green _ => simp [VΓ, mem_vSet, vCls, hfw]
      | cycleX c => cases c <;> simp [VegaForward, hfw] at hw <;> simp [mem_vSet, vCls, hfw]
      | cycleY c => cases c <;> simp [VegaForward, hfw] at hw <;> simp [mem_vSet, vCls, hfw]
      | apexX | apexY => simp [VegaForward, hfw] at hw
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hle
    dsimp only [VΓ, Nri, Ng0] at hle
    have hu : (VΓ ∪ vSet f 3 ∪ vSet f 6 ∪ vSet f 5 ∪ vSet f 8).card ≤
        VΓ.card + (vSet f 3).card + (vSet f 6).card + (vSet f 5).card + (vSet f 8).card := by
      calc (VΓ ∪ vSet f 3 ∪ vSet f 6 ∪ vSet f 5 ∪ vSet f 8).card
          ≤ (VΓ ∪ vSet f 3 ∪ vSet f 6 ∪ vSet f 5).card + (vSet f 8).card := Finset.card_union_le _ _
        _ ≤ (VΓ ∪ vSet f 3 ∪ vSet f 6).card + (vSet f 5).card + (vSet f 8).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ (VΓ ∪ vSet f 3).card + (vSet f 6).card + (vSet f 5).card + (vSet f 8).card := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
        _ ≤ VΓ.card + (vSet f 3).card + (vSet f 6).card + (vSet f 5).card + (vSet f 8).card := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _
    dsimp only [VΓ] at hu; omega

lemma vega_prop43 {n i : ℕ} (hi : 2 ≤ i) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {dY dR : Bool} {f : Fin n → VegaVertex i} (hV : VegaBlowup G dY dR f)
    (hdeg : OneThirdMinimumDegree G) :
    (i - 1) * ((vSet f 9).card + (vSet f 10).card + 1) ≤ (vSet f 0).card ∧
    (i - 1) * ((vSet f 9).card + (vSet f 10).card + 1) ≤ (vSet f 2).card := by
  classical
  let Vx := vSet f 9
  let Vy := vSet f 10
  have hVxy : (Vx ∪ Vy).card = Vx.card + Vy.card :=
    Finset.card_union_of_disjoint (vSet_disjoint f (by decide))
  have hVxy_le : Vx.card + Vy.card ≤ n := by
    rw [← hVxy]; exact le_trans (Finset.card_le_univ _) (by simp)
  have h43_r : ∀ k : Fin (i - 1), Vx.card + Vy.card + 1 ≤
      (Finset.univ.filter (fun w : Fin n => f w = .red ⟨k.val + 1, by omega⟩)).card := by
    intro k
    let Nr := Finset.univ.filter (fun w : Fin n => VegaForward (.red ⟨k.val + 1, by omega⟩) (f w) ∨ VegaForward (f w) (.red ⟨k.val + 1, by omega⟩))
    let Nb := Finset.univ.filter (fun w : Fin n => VegaForward (.blue ⟨k.val + 1, by omega⟩) (f w) ∨ VegaForward (f w) (.blue ⟨k.val + 1, by omega⟩))
    let Ng := Finset.univ.filter (fun w : Fin n => VegaForward (.green k) (f w) ∨ VegaForward (f w) (.green k))
    have hdr := vega_deg_of hV hdeg (.red ⟨k.val + 1, by omega⟩) (Or.inr (by dsimp; omega))
    have hdb := vega_deg_of hV hdeg (.blue ⟨k.val + 1, by omega⟩) trivial
    have hdg := vega_deg_of hV hdeg (.green k) trivial
    let Rk := Finset.univ.filter (fun w : Fin n => f w = .red ⟨k.val + 1, by omega⟩)
    have hsum_ind : Nr.card + Nb.card + Ng.card ≤ n - (Vx.card + Vy.card) + Rk.card := by
      have h1 : Nr.card + Nb.card + Ng.card = ∑ w : Fin n, ((if w ∈ Nr then 1 else 0) + (if w ∈ Nb then 1 else 0) + (if w ∈ Ng then 1 else 0)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
      have h2 : ∑ w : Fin n, ((if w ∈ Nr then 1 else 0) + (if w ∈ Nb then 1 else 0) + (if w ∈ Ng then 1 else 0)) ≤
          ∑ w : Fin n, ((if w ∈ Vx ∪ Vy then 0 else 1) + (if w ∈ Rk then 1 else 0)) := by
        refine Finset.sum_le_sum (fun w _ => ?_)
        simp only [Nr, Nb, Ng, Rk, Vx, Vy, Finset.mem_union, mem_vSet, Finset.mem_filter, Finset.mem_univ, true_and]
        cases hfw : f w with
        | red j =>
          simp only [VegaForward, vCls, hfw, false_or, or_false]
          have h9 : ¬ ((0 : Fin 11) = 9 ∨ (0 : Fin 11) = 10) := by decide
          simp only [h9, ↓reduceIte]
          by_cases hj : j.val = k.val + 1
          · have hjeq : j = ⟨k.val + 1, by omega⟩ := Fin.ext hj
            rw [hjeq]; simp
          · have hne : j ≠ ⟨k.val + 1, by omega⟩ := fun h => hj (congrArg Fin.val h)
            split_ifs <;> omega
        | blue b =>
          have h9 : ¬ ((1 : Fin 11) = 9 ∨ (1 : Fin 11) = 10) := by decide
          simp only [VegaForward, vCls, hfw, false_or, or_false, reduceCtorEq, h9, ↓reduceIte]
          split_ifs <;> omega
        | green g =>
          have h9 : ¬ ((2 : Fin 11) = 9 ∨ (2 : Fin 11) = 10) := by decide
          simp only [VegaForward, vCls, hfw, false_or, or_false, reduceCtorEq, h9, ↓reduceIte]
          split_ifs <;> omega
        | cycleX c => cases c <;> simp [VegaForward, vCls, hfw]
        | cycleY c => cases c <;> simp [VegaForward, vCls, hfw]
        | apexX => simp [VegaForward, vCls, hfw]
        | apexY => simp [VegaForward, vCls, hfw]
      have h3 : ∑ w : Fin n, ((if w ∈ Vx ∪ Vy then 0 else 1) + (if w ∈ Rk then 1 else 0)) =
          n - (Vx ∪ Vy).card + Rk.card := by
        rw [Finset.sum_add_distrib]
        have ha : ∑ w : Fin n, (if w ∈ Vx ∪ Vy then 0 else 1) = (Finset.univ \ (Vx ∪ Vy)).card := by
          trans ∑ w : Fin n, (if w ∉ Vx ∪ Vy then 1 else 0)
          · congr 1; ext w; split_ifs <;> omega
          · rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext w; simp
        have hb : ∑ w : Fin n, (if w ∈ Rk then 1 else 0) = Rk.card := by simp [Finset.sum_boole]
        rw [ha, hb, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
      have hVxy' : (Vx ∪ Vy).card = Vx.card + Vy.card := hVxy
      rw [hVxy'] at h3; omega
    dsimp only [Nr, Nb, Ng, Rk] at hsum_ind; omega
  have h43_g : ∀ k : Fin (i - 1), Vx.card + Vy.card + 1 ≤
      (Finset.univ.filter (fun w : Fin n => f w = .green k)).card := by
    intro k
    let Nr := Finset.univ.filter (fun w : Fin n => VegaForward (.red ⟨k.val + 1, by omega⟩) (f w) ∨ VegaForward (f w) (.red ⟨k.val + 1, by omega⟩))
    let Nb := Finset.univ.filter (fun w : Fin n => VegaForward (.blue ⟨k.val, by omega⟩) (f w) ∨ VegaForward (f w) (.blue ⟨k.val, by omega⟩))
    let Ng := Finset.univ.filter (fun w : Fin n => VegaForward (.green k) (f w) ∨ VegaForward (f w) (.green k))
    have hdr := vega_deg_of hV hdeg (.red ⟨k.val + 1, by omega⟩) (Or.inr (by dsimp; omega))
    have hdb := vega_deg_of hV hdeg (.blue ⟨k.val, by omega⟩) trivial
    have hdg := vega_deg_of hV hdeg (.green k) trivial
    let Gk := Finset.univ.filter (fun w : Fin n => f w = .green k)
    have hsum_ind : Nr.card + Nb.card + Ng.card ≤ n - (Vx.card + Vy.card) + Gk.card := by
      have h1 : Nr.card + Nb.card + Ng.card = ∑ w : Fin n, ((if w ∈ Nr then 1 else 0) + (if w ∈ Nb then 1 else 0) + (if w ∈ Ng then 1 else 0)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
      have h2 : ∑ w : Fin n, ((if w ∈ Nr then 1 else 0) + (if w ∈ Nb then 1 else 0) + (if w ∈ Ng then 1 else 0)) ≤
          ∑ w : Fin n, ((if w ∈ Vx ∪ Vy then 0 else 1) + (if w ∈ Gk then 1 else 0)) := by
        refine Finset.sum_le_sum (fun w _ => ?_)
        simp only [Nr, Nb, Ng, Gk, Vx, Vy, Finset.mem_union, mem_vSet, Finset.mem_filter, Finset.mem_univ, true_and]
        cases hfw : f w with
        | red j =>
          have h9 : ¬ ((0 : Fin 11) = 9 ∨ (0 : Fin 11) = 10) := by decide
          simp only [VegaForward, vCls, hfw, false_or, or_false, reduceCtorEq, h9, ↓reduceIte]
          split_ifs <;> omega
        | blue b =>
          have h9 : ¬ ((1 : Fin 11) = 9 ∨ (1 : Fin 11) = 10) := by decide
          simp only [VegaForward, vCls, hfw, false_or, or_false, reduceCtorEq, h9, ↓reduceIte]
          split_ifs <;> omega
        | green g =>
          have h9 : ¬ ((2 : Fin 11) = 9 ∨ (2 : Fin 11) = 10) := by decide
          simp only [VegaForward, vCls, hfw, false_or, or_false, h9, ↓reduceIte]
          by_cases hg : g = k
          · subst hg; simp
          · have hgv : g.val ≠ k.val := fun h => hg (Fin.ext h)
            split_ifs <;> omega
        | cycleX c => cases c <;> simp [VegaForward, vCls, hfw]
        | cycleY c => cases c <;> simp [VegaForward, vCls, hfw]
        | apexX => simp [VegaForward, vCls, hfw]
        | apexY => simp [VegaForward, vCls, hfw]
      have h3 : ∑ w : Fin n, ((if w ∈ Vx ∪ Vy then 0 else 1) + (if w ∈ Gk then 1 else 0)) =
          n - (Vx ∪ Vy).card + Gk.card := by
        rw [Finset.sum_add_distrib]
        have ha : ∑ w : Fin n, (if w ∈ Vx ∪ Vy then 0 else 1) = (Finset.univ \ (Vx ∪ Vy)).card := by
          trans ∑ w : Fin n, (if w ∉ Vx ∪ Vy then 1 else 0)
          · congr 1; ext w; split_ifs <;> omega
          · rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext w; simp
        have hb : ∑ w : Fin n, (if w ∈ Gk then 1 else 0) = Gk.card := by simp [Finset.sum_boole]
        rw [ha, hb, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
      have hVxy' : (Vx ∪ Vy).card = Vx.card + Vy.card := hVxy
      rw [hVxy'] at h3; omega
    dsimp only [Nr, Nb, Ng, Gk] at hsum_ind; omega
  constructor
  · have hdisj_bi : (Finset.univ : Finset (Fin (i - 1))).biUnion (fun k => Finset.univ.filter (fun w : Fin n => f w = .red ⟨k.val + 1, by omega⟩)) ⊆ vSet f 0 := by
      intro w hw; rcases Finset.mem_biUnion.mp hw with ⟨k, _, hwk⟩
      have hfw := (Finset.mem_filter.mp hwk).2; simp [mem_vSet, vCls, hfw]
    have hpw : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (i - 1)))) (fun k : Fin (i - 1) => Finset.univ.filter (fun w : Fin n => f w = .red ⟨k.val + 1, by omega⟩)) := by
      intro k1 _ k2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro w h1 h2
      have := ((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2
      injection this with hfin
      exact hne (Fin.ext (by have := congrArg Fin.val hfin; dsimp at this; omega))
    calc (i - 1) * (Vx.card + Vy.card + 1)
        = ∑ _k : Fin (i - 1), (Vx.card + Vy.card + 1) := by simp
      _ ≤ ∑ k : Fin (i - 1), (Finset.univ.filter (fun w : Fin n => f w = .red ⟨k.val + 1, by omega⟩)).card := Finset.sum_le_sum (fun k _ => h43_r k)
      _ = ((Finset.univ : Finset (Fin (i - 1))).biUnion (fun k => Finset.univ.filter (fun w : Fin n => f w = .red ⟨k.val + 1, by omega⟩))).card := (Finset.card_biUnion hpw).symm
      _ ≤ (vSet f 0).card := Finset.card_le_card hdisj_bi
  · have hdisj_bi : (Finset.univ : Finset (Fin (i - 1))).biUnion (fun k => Finset.univ.filter (fun w : Fin n => f w = .green k)) ⊆ vSet f 2 := by
      intro w hw; rcases Finset.mem_biUnion.mp hw with ⟨k, _, hwk⟩
      have hfw := (Finset.mem_filter.mp hwk).2; simp [mem_vSet, vCls, hfw]
    have hpw : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (i - 1)))) (fun k : Fin (i - 1) => Finset.univ.filter (fun w : Fin n => f w = .green k)) := by
      intro k1 _ k2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro w h1 h2
      have := ((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2
      injection this with hfin; exact hne hfin
    calc (i - 1) * (Vx.card + Vy.card + 1)
        = ∑ _k : Fin (i - 1), (Vx.card + Vy.card + 1) := by simp
      _ ≤ ∑ k : Fin (i - 1), (Finset.univ.filter (fun w : Fin n => f w = .green k)).card := Finset.sum_le_sum (fun k _ => h43_g k)
      _ = ((Finset.univ : Finset (Fin (i - 1))).biUnion (fun k => Finset.univ.filter (fun w : Fin n => f w = .green k))).card := (Finset.card_biUnion hpw).symm
      _ ≤ (vSet f 2).card := Finset.card_le_card hdisj_bi

lemma vega_edge_VR {i : ℕ} {dY dR : Bool} {a b : VegaVertex i}
    (ha : vCls a = 4 ∨ vCls a = 7 ∨ vCls a = 5 ∨ vCls a = 8 ∨ vCls a = 9 ∨ vCls a = 10)
    (hb : vCls b = 4 ∨ vCls b = 7 ∨ vCls b = 5 ∨ vCls b = 8 ∨ vCls b = 9 ∨ vCls b = 10)
    (hadj : VegaAdj dY dR a b) :
    (((vCls a = 4 ∨ vCls a = 10) ∧ (vCls b = 8 ∨ vCls b = 9)) ∨
     ((vCls a = 8 ∨ vCls a = 9) ∧ (vCls b = 4 ∨ vCls b = 10))) ∨
    (((vCls a = 5 ∨ vCls a = 10) ∧ (vCls b = 7 ∨ vCls b = 9)) ∨
     ((vCls a = 7 ∨ vCls a = 9) ∧ (vCls b = 5 ∨ vCls b = 10))) := by
  cases a with
  | cycleX ca => cases ca <;> cases b with
    | cycleX cb => cases cb <;> simp [vCls, VegaAdj, VegaForward] at ha hb hadj ⊢
    | cycleY cb => cases cb <;> simp [vCls, VegaAdj, VegaForward] at ha hb hadj ⊢
    | _ => simp [vCls, VegaAdj, VegaForward] at ha hb hadj ⊢
  | cycleY ca => cases ca <;> cases b with
    | cycleX cb => cases cb <;> simp [vCls, VegaAdj, VegaForward] at ha hb hadj ⊢
    | cycleY cb => cases cb <;> simp [vCls, VegaAdj, VegaForward] at ha hb hadj ⊢
    | _ => simp [vCls, VegaAdj, VegaForward] at ha hb hadj ⊢
  | apexX | apexY => cases b with
    | cycleX cb => cases cb <;> simp [vCls, VegaAdj, VegaForward] at ha hb hadj ⊢
    | cycleY cb => cases cb <;> simp [vCls, VegaAdj, VegaForward] at ha hb hadj ⊢
    | _ => simp [vCls, VegaAdj, VegaForward] at ha hb hadj ⊢
  | _ => simp [vCls] at ha

lemma vega_edge_VB {i : ℕ} {dY dR : Bool} {a b : VegaVertex i}
    (ha : vCls a = 3 ∨ vCls a = 6 ∨ vCls a = 5 ∨ vCls a = 8 ∨ vCls a = 9 ∨ vCls a = 10)
    (hb : vCls b = 3 ∨ vCls b = 6 ∨ vCls b = 5 ∨ vCls b = 8 ∨ vCls b = 9 ∨ vCls b = 10)
    (hadj : VegaAdj dY dR a b) :
    (((vCls a = 3 ∨ vCls a = 10) ∧ (vCls b = 8 ∨ vCls b = 9)) ∨
     ((vCls a = 8 ∨ vCls a = 9) ∧ (vCls b = 3 ∨ vCls b = 10))) ∨
    (((vCls a = 5 ∨ vCls a = 10) ∧ (vCls b = 6 ∨ vCls b = 9)) ∨
     ((vCls a = 6 ∨ vCls a = 9) ∧ (vCls b = 5 ∨ vCls b = 10))) := by
  cases a with
  | cycleX ca => cases ca <;> cases b with
    | cycleX cb => cases cb <;> simp [vCls, VegaAdj, VegaForward] at ha hb hadj ⊢
    | cycleY cb => cases cb <;> simp [vCls, VegaAdj, VegaForward] at ha hb hadj ⊢
    | _ => simp [vCls, VegaAdj, VegaForward] at ha hb hadj ⊢
  | cycleY ca => cases ca <;> cases b with
    | cycleX cb => cases cb <;> simp [vCls, VegaAdj, VegaForward] at ha hb hadj ⊢
    | cycleY cb => cases cb <;> simp [vCls, VegaAdj, VegaForward] at ha hb hadj ⊢
    | _ => simp [vCls, VegaAdj, VegaForward] at ha hb hadj ⊢
  | apexX | apexY => cases b with
    | cycleX cb => cases cb <;> simp [vCls, VegaAdj, VegaForward] at ha hb hadj ⊢
    | cycleY cb => cases cb <;> simp [vCls, VegaAdj, VegaForward] at ha hb hadj ⊢
    | _ => simp [vCls, VegaAdj, VegaForward] at ha hb hadj ⊢
  | _ => simp [vCls] at ha

lemma vega_case1_VR {n i : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {dY dR : Bool} {f : Fin n → VegaVertex i} (hV : VegaBlowup G dY dR f)
    (hVR_big : n ≤ 10 * (vSet f 0).card)
    (hvxb_gt_vxg : (vSet f 5).card < (vSet f 4).card)
    (hvyb_gt_vyg : (vSet f 8).card < (vSet f 7).card)
    (hxy15 : 15 * ((vSet f 9).card + (vSet f 10).card) < n)
    (hdeg_xr : n < 3 * ((vSet f 0).card + (vSet f 7).card + (vSet f 8).card + (vSet f 9).card))
    (hdeg_yr : n < 3 * ((vSet f 0).card + (vSet f 4).card + (vSet f 5).card + (vSet f 10).card))
    (hC_lb : n < 3 * ((vSet f 4).card + (vSet f 7).card + (vSet f 5).card + (vSet f 8).card + (vSet f 9).card + (vSet f 10).card)) :
    HasSparseHalf G := by
  classical
  let VR := vSet f 0; let Vxb := vSet f 4; let Vxg := vSet f 5
  let Vyb := vSet f 7; let Vyg := vSet f 8; let Vx := vSet f 9; let Vy := vSet f 10
  change n ≤ 10 * VR.card at hVR_big
  change Vxg.card < Vxb.card at hvxb_gt_vxg
  change Vyg.card < Vyb.card at hvyb_gt_vyg
  change 15 * (Vx.card + Vy.card) < n at hxy15
  change n < 3 * (VR.card + Vyb.card + Vyg.card + Vx.card) at hdeg_xr
  change n < 3 * (VR.card + Vxb.card + Vxg.card + Vy.card) at hdeg_yr
  change n < 3 * (Vxb.card + Vyb.card + Vxg.card + Vyg.card + Vx.card + Vy.card) at hC_lb
  by_cases hVR_half : n / 2 ≤ VR.card
  · obtain ⟨S, hSVR, hScard⟩ := Finset.exists_subset_card_eq hVR_half
    refine hasSparseHalf_of_ordered G S hScard ?_
    have h0 : ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨u, v⟩ hp hadj
      rw [Finset.mem_product] at hp
      have hu := mem_vSet.mp (hSVR hp.1)
      have hv := mem_vSet.mp (hSVR hp.2)
      have hfv := (hV.2.2 u v).mp hadj
      cases hfu : f u with
      | red _ => cases hfv' : f v with
        | red _ => simp [VegaAdj, VegaForward, hfu, hfv'] at hfv
        | cycleX c => cases c <;> (simp only [vCls, hfv'] at hv; omega)
        | cycleY c => cases c <;> (simp only [vCls, hfv'] at hv; omega)
        | _ => simp only [vCls, hfv'] at hv; omega
      | cycleX c => cases c <;> (simp only [vCls, hfu] at hu; omega)
      | cycleY c => cases c <;> (simp only [vCls, hfu] at hu; omega)
      | _ => simp only [vCls, hfu] at hu; omega
    convert (show 25 * ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤ n ^ 2 by rw [h0]; omega)
  · push Not at hVR_half
    have hcomp := complete_border_aux (G := G) (n := n) VR Vxb Vyb Vxg Vyg Vx Vy
      (vSet_disjoint f (by decide)) (vSet_disjoint f (by decide)) (vSet_disjoint f (by decide))
      (vSet_disjoint f (by decide)) (vSet_disjoint f (by decide)) (vSet_disjoint f (by decide))
      (vSet_disjoint f (by decide)) (vSet_disjoint f (by decide)) (vSet_disjoint f (by decide))
      (vSet_disjoint f (by decide)) (vSet_disjoint f (by decide)) (vSet_disjoint f (by decide))
      (vSet_disjoint f (by decide)) (vSet_disjoint f (by decide)) (vSet_disjoint f (by decide))
      (vSet_disjoint f (by decide)) (vSet_disjoint f (by decide)) (vSet_disjoint f (by decide))
      (vSet_disjoint f (by decide)) (vSet_disjoint f (by decide)) (vSet_disjoint f (by decide))
      (by
        intro u hu v hv hadj
        have hfv := (hV.2.2 u v).mp hadj
        have hu' := mem_vSet.mp hu
        simp only [Finset.mem_union, VR, Vxb, Vyb, Vxg, Vyg, Vx, Vy, mem_vSet] at hv
        cases hfu : f u with
        | red _ =>
          cases hfv' : f v with
          | red _ | apexX | apexY => rw [hfu, hfv'] at hfv; simp [VegaAdj, VegaForward] at hfv
          | blue _ | green _ => simp [vCls, hfv'] at hv
          | cycleX c => rw [hfu, hfv'] at hfv; cases c <;> simp [VegaAdj, VegaForward] at hfv; simp [vCls, hfv'] at hv
          | cycleY c => rw [hfu, hfv'] at hfv; cases c <;> simp [VegaAdj, VegaForward] at hfv; simp [vCls, hfv'] at hv
        | cycleX c => cases c <;> (simp only [vCls, hfu] at hu'; omega)
        | cycleY c => cases c <;> (simp only [vCls, hfu] at hu'; omega)
        | _ => simp only [vCls, hfu] at hu'; omega)
      (by
        intro u hu v hv hadj
        simp only [Finset.mem_union, Vxb, Vyb, Vxg, Vyg, Vx, Vy, mem_vSet] at hu hv ⊢
        have hu' : vCls (f u) = 4 ∨ vCls (f u) = 7 ∨ vCls (f u) = 5 ∨ vCls (f u) = 8 ∨ vCls (f u) = 9 ∨ vCls (f u) = 10 := by
          rcases hu with (((((h|h)|h)|h)|h)|h) <;> simp [h]
        have hv' : vCls (f v) = 4 ∨ vCls (f v) = 7 ∨ vCls (f v) = 5 ∨ vCls (f v) = 8 ∨ vCls (f v) = 9 ∨ vCls (f v) = 10 := by
          rcases hv with (((((h|h)|h)|h)|h)|h) <;> simp [h]
        exact vega_edge_VR hu' hv' ((hV.2.2 u v).mp hadj))
      (by omega) (by omega)
    let m := n / 2 - VR.card
    let c := Vxb.card + Vyb.card + Vxg.card + Vyg.card
    by_cases hmc : m ≤ c
    · obtain ⟨S, hScard, hSord⟩ := hcomp.1 hmc
      refine hasSparseHalf_of_ordered G S hScard ?_
      have hc2 : 2 ≤ c := by omega
      have hcpos : 0 < c * (c - 1) := Nat.mul_pos (by omega) (by omega)
      have hord_c : 4 * (2 * (Vxb.card * Vyg.card + Vxg.card * Vyb.card)) ≤ c ^ 2 := by
        dsimp only [c]; zify
        have h1 : (0 : ℤ) ≤ ((Vxb.card : ℤ) - Vxg.card) * ((Vyb.card : ℤ) - Vyg.card) :=
          mul_nonneg (sub_nonneg.mpr (by exact_mod_cast le_of_lt hvxb_gt_vxg)) (sub_nonneg.mpr (by exact_mod_cast le_of_lt hvyb_gt_vyg))
        nlinarith [sq_nonneg ((Vxb.card : ℤ) - Vyb.card + Vxg.card - Vyg.card), h1]
      have hstep1 : c * (c - 1) * (4 * ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card) ≤ m * (m - 1) * c ^ 2 := by
        calc c * (c - 1) * (4 * ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card)
            = 4 * (c * (c - 1) * ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card) := by ring
          _ ≤ 4 * (m * (m - 1) * (2 * (Vxb.card * Vyg.card + Vxg.card * Vyb.card))) := Nat.mul_le_mul_left 4 hSord
          _ = m * (m - 1) * (4 * (2 * (Vxb.card * Vyg.card + Vxg.card * Vyb.card))) := by ring
          _ ≤ m * (m - 1) * c ^ 2 := Nat.mul_le_mul_left _ hord_c
      have hstep2 : m * (m - 1) * c ^ 2 ≤ c * (c - 1) * m ^ 2 := by
        zify [show 1 ≤ c by omega]
        by_cases hm0 : m = 0
        · rw [hm0]; simp
        · zify [show 1 ≤ m by omega]
          have h1 : (0 : ℤ) ≤ (m : ℤ) * (c : ℤ) * ((c : ℤ) - m) :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sub_nonneg.mpr (by exact_mod_cast hmc))
          linarith
      have h4ord : 4 * ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤ m ^ 2 :=
        Nat.le_of_mul_le_mul_left (le_trans hstep1 hstep2) hcpos
      have h5m : 5 * m ≤ 2 * n := by omega
      have hsq : 25 * m ^ 2 ≤ 4 * n ^ 2 := by
        calc 25 * m ^ 2 = (5 * m) ^ 2 := by ring
          _ ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left h5m 2
          _ = 4 * n ^ 2 := by ring
      have hres : 25 * ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤ n ^ 2 := by omega
      exact hres
    · push Not at hmc
      obtain ⟨S, hScard, bx, by_, hbxby, hSord⟩ := hcomp.2 hmc
      refine hasSparseHalf_of_ordered G S hScard ?_
      have h4ord : 4 * ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤ (2 * m - c) ^ 2 := by
        have h8 : 8 * ((Vxb.card + by_) * (Vyg.card + bx) + (Vxg.card + by_) * (Vyb.card + bx)) ≤ (2 * m - c) ^ 2 := by
          have h2m : 2 * m - c = c + 2 * (bx + by_) := by omega
          rw [h2m]; dsimp only [c]; zify
          have h1 : (0 : ℤ) ≤ ((Vxb.card : ℤ) - Vxg.card) * ((Vyb.card : ℤ) - Vyg.card) :=
            mul_nonneg (sub_nonneg.mpr (by exact_mod_cast le_of_lt hvxb_gt_vxg)) (sub_nonneg.mpr (by exact_mod_cast le_of_lt hvyb_gt_vyg))
          nlinarith [sq_nonneg ((Vxb.card : ℤ) - Vyb.card + Vxg.card - Vyg.card + 2 * by_ - 2 * bx), h1]
        omega
      have h2mc : 3 * (2 * m - c) < n + 3 * (Vx.card + Vy.card) := by omega
      have h5 : 5 * (2 * m - c) ≤ 2 * n := by omega
      have hsq : 25 * (2 * m - c) ^ 2 ≤ 4 * n ^ 2 := by
        calc 25 * (2 * m - c) ^ 2 = (5 * (2 * m - c)) ^ 2 := by ring
          _ ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left h5 2
          _ = 4 * n ^ 2 := by ring
      have hres : 25 * ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤ n ^ 2 := by omega
      exact hres

lemma vega_case2_VB {n i : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {dY dR : Bool} {f : Fin n → VegaVertex i} (hV : VegaBlowup G dY dR f)
    (hdeg_xb : n < 3 * ((vSet f 1).card + (vSet f 6).card + (vSet f 8).card + (vSet f 9).card))
    (hdeg_yb : n < 3 * ((vSet f 1).card + (vSet f 3).card + (vSet f 5).card + (vSet f 10).card))
    (hC_lb : n < 3 * ((vSet f 3).card + (vSet f 6).card + (vSet f 5).card + (vSet f 8).card + (vSet f 9).card + (vSet f 10).card))
    (hdiff1 : (vSet f 3).card + (vSet f 8).card ≤ (vSet f 5).card + (vSet f 6).card + ((vSet f 9).card + (vSet f 10).card))
    (hdiff2 : (vSet f 5).card + (vSet f 6).card ≤ (vSet f 3).card + (vSet f 8).card + ((vSet f 9).card + (vSet f 10).card))
    (K S_num : ℕ)
    (hSxy : S_num * ((vSet f 9).card + (vSet f 10).card) < n)
    (hVBK : K ≤ 10000 * (vSet f 1).card)
    (hcheck1 : ∀ (a b : ℕ), 10000 * a ≤ 5000 * n - K → S_num * b ≤ n → 25 * (a ^ 2 + b ^ 2) ≤ 4 * n ^ 2)
    (hcheck2 : ∀ (a b : ℕ), 3 * a ≤ n + 3 * b → S_num * b ≤ n → 25 * (a ^ 2 + b ^ 2) ≤ 4 * n ^ 2) :
    HasSparseHalf G := by
  classical
  let VB := vSet f 1; let Vxr := vSet f 3; let Vxg := vSet f 5
  let Vyr := vSet f 6; let Vyg := vSet f 8; let Vx := vSet f 9; let Vy := vSet f 10
  change n < 3 * (VB.card + Vyr.card + Vyg.card + Vx.card) at hdeg_xb
  change n < 3 * (VB.card + Vxr.card + Vxg.card + Vy.card) at hdeg_yb
  change n < 3 * (Vxr.card + Vyr.card + Vxg.card + Vyg.card + Vx.card + Vy.card) at hC_lb
  change Vxr.card + Vyg.card ≤ Vxg.card + Vyr.card + (Vx.card + Vy.card) at hdiff1
  change Vxg.card + Vyr.card ≤ Vxr.card + Vyg.card + (Vx.card + Vy.card) at hdiff2
  change S_num * (Vx.card + Vy.card) < n at hSxy
  change K ≤ 10000 * VB.card at hVBK
  by_cases hVB_half : n / 2 ≤ VB.card
  · obtain ⟨S, hSVB, hScard⟩ := Finset.exists_subset_card_eq hVB_half
    refine hasSparseHalf_of_ordered G S hScard ?_
    have h0 : ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨u, v⟩ hp hadj
      rw [Finset.mem_product] at hp
      have hu := mem_vSet.mp (hSVB hp.1)
      have hv := mem_vSet.mp (hSVB hp.2)
      have hfv := (hV.2.2 u v).mp hadj
      cases hfu : f u with
      | blue _ => cases hfv' : f v with
        | blue _ => simp [VegaAdj, VegaForward, hfu, hfv'] at hfv
        | cycleX c => cases c <;> (simp only [vCls, hfv'] at hv; omega)
        | cycleY c => cases c <;> (simp only [vCls, hfv'] at hv; omega)
        | _ => simp only [vCls, hfv'] at hv; omega
      | cycleX c => cases c <;> (simp only [vCls, hfu] at hu; omega)
      | cycleY c => cases c <;> (simp only [vCls, hfu] at hu; omega)
      | _ => simp only [vCls, hfu] at hu; omega
    convert (show 25 * ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤ n ^ 2 by rw [h0]; omega)
  · push Not at hVB_half
    have hcomp := complete_border_aux (G := G) (n := n) VB Vxr Vyr Vxg Vyg Vx Vy
      (vSet_disjoint f (by decide)) (vSet_disjoint f (by decide)) (vSet_disjoint f (by decide))
      (vSet_disjoint f (by decide)) (vSet_disjoint f (by decide)) (vSet_disjoint f (by decide))
      (vSet_disjoint f (by decide)) (vSet_disjoint f (by decide)) (vSet_disjoint f (by decide))
      (vSet_disjoint f (by decide)) (vSet_disjoint f (by decide)) (vSet_disjoint f (by decide))
      (vSet_disjoint f (by decide)) (vSet_disjoint f (by decide)) (vSet_disjoint f (by decide))
      (vSet_disjoint f (by decide)) (vSet_disjoint f (by decide)) (vSet_disjoint f (by decide))
      (vSet_disjoint f (by decide)) (vSet_disjoint f (by decide)) (vSet_disjoint f (by decide))
      (by
        intro u hu v hv hadj
        have hfv := (hV.2.2 u v).mp hadj
        have hu' := mem_vSet.mp hu
        simp only [Finset.mem_union, VB, Vxr, Vyr, Vxg, Vyg, Vx, Vy, mem_vSet] at hv
        cases hfu : f u with
        | blue _ =>
          cases hfv' : f v with
          | blue _ | apexX | apexY => rw [hfu, hfv'] at hfv; simp [VegaAdj, VegaForward] at hfv
          | red _ | green _ => simp [vCls, hfv'] at hv
          | cycleX c => rw [hfu, hfv'] at hfv; cases c <;> simp [VegaAdj, VegaForward] at hfv; simp [vCls, hfv'] at hv
          | cycleY c => rw [hfu, hfv'] at hfv; cases c <;> simp [VegaAdj, VegaForward] at hfv; simp [vCls, hfv'] at hv
        | cycleX c => cases c <;> (simp only [vCls, hfu] at hu'; omega)
        | cycleY c => cases c <;> (simp only [vCls, hfu] at hu'; omega)
        | _ => simp only [vCls, hfu] at hu'; omega)
      (by
        intro u hu v hv hadj
        simp only [Finset.mem_union, Vxr, Vyr, Vxg, Vyg, Vx, Vy, mem_vSet] at hu hv ⊢
        have hu' : vCls (f u) = 3 ∨ vCls (f u) = 6 ∨ vCls (f u) = 5 ∨ vCls (f u) = 8 ∨ vCls (f u) = 9 ∨ vCls (f u) = 10 := by
          rcases hu with (((((h|h)|h)|h)|h)|h) <;> simp [h]
        have hv' : vCls (f v) = 3 ∨ vCls (f v) = 6 ∨ vCls (f v) = 5 ∨ vCls (f v) = 8 ∨ vCls (f v) = 9 ∨ vCls (f v) = 10 := by
          rcases hv with (((((h|h)|h)|h)|h)|h) <;> simp [h]
        exact vega_edge_VB hu' hv' ((hV.2.2 u v).mp hadj))
      (by omega) (by omega)
    let m := n / 2 - VB.card
    let c := Vxr.card + Vyr.card + Vxg.card + Vyg.card
    let h1 := Vxr.card + Vyg.card
    let h2 := Vxg.card + Vyr.card
    by_cases hmc : m ≤ c
    · by_cases hc1 : c ≤ 1
      · have hm1 : m = 1 := by omega
        have hc_eq1 : c = 1 := by omega
        have hCne : (Vxr ∪ Vyr ∪ Vxg ∪ Vyg).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro hemp
          have : Vxr = ∅ ∧ Vyr = ∅ ∧ Vxg = ∅ ∧ Vyg = ∅ := by
            simp only [Finset.union_eq_empty] at hemp; tauto
          rcases this with ⟨e1, e2, e3, e4⟩
          simp [c, e1, e2, e3, e4] at hc_eq1
        obtain ⟨a, ha⟩ := hCne
        have ha_notin : a ∉ VB := by
          intro hvb
          simp only [VB, Vxr, Vyr, Vxg, Vyg, Finset.mem_union, mem_vSet] at hvb ha
          omega
        refine hasSparseHalf_of_ordered G (insert a VB) (by rw [Finset.card_insert_of_notMem ha_notin]; omega) ?_
        have h0 : (((insert a VB) ×ˢ (insert a VB)).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ⟨u, v⟩ hp hadj
          rw [Finset.mem_product, Finset.mem_insert, Finset.mem_insert] at hp
          have hfv := (hV.2.2 u v).mp hadj
          rcases hp with ⟨hu | hu, hv | hv⟩
          · rw [hu, hv] at hadj; exact G.ne_of_adj hadj rfl
          · rw [hu] at hadj; have hfv := (hV.2.2 a v).mp hadj
            simp only [VB, Vxr, Vyr, Vxg, Vyg, Finset.mem_union, mem_vSet] at ha hv
            cases hfb : f v with
            | blue _ => cases hfa : f a with
              | cycleX cx => cases cx <;> simp [vCls, hfa, hfb, VegaAdj, VegaForward] at ha hfv
              | cycleY cy => cases cy <;> simp [vCls, hfa, hfb, VegaAdj, VegaForward] at ha hfv
              | _ => simp [vCls, hfa] at ha
            | cycleX c => cases c <;> simp [vCls, hfb] at hv
            | cycleY c => cases c <;> simp [vCls, hfb] at hv
            | _ => simp [vCls, hfb] at hv
          · rw [hv] at hadj; have hfv := (hV.2.2 u a).mp hadj
            simp only [VB, Vxr, Vyr, Vxg, Vyg, Finset.mem_union, mem_vSet] at ha hu
            cases hfb : f u with
            | blue _ => cases hfa : f a with
              | cycleX cx => cases cx <;> simp [vCls, hfa, hfb, VegaAdj, VegaForward] at ha hfv
              | cycleY cy => cases cy <;> simp [vCls, hfa, hfb, VegaAdj, VegaForward] at ha hfv
              | _ => simp [vCls, hfa] at ha
            | cycleX c => cases c <;> simp [vCls, hfb] at hu
            | cycleY c => cases c <;> simp [vCls, hfb] at hu
            | _ => simp [vCls, hfb] at hu
          · simp only [VB, mem_vSet] at hu hv
            cases hfu : f u with
            | blue _ => cases hfv' : f v with
              | blue _ => simp [VegaAdj, VegaForward, hfu, hfv'] at hfv
              | cycleX c => cases c <;> (simp only [vCls, hfv'] at hv; omega)
              | cycleY c => cases c <;> (simp only [vCls, hfv'] at hv; omega)
              | _ => simp only [vCls, hfv'] at hv; omega
            | cycleX c => cases c <;> (simp only [vCls, hfu] at hu; omega)
            | cycleY c => cases c <;> (simp only [vCls, hfu] at hu; omega)
            | _ => simp only [vCls, hfu] at hu; omega
        convert (show 25 * (((insert a VB) ×ˢ (insert a VB)).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤ n ^ 2 by rw [h0]; omega)
      · obtain ⟨S, hScard, hSord⟩ := hcomp.1 hmc
        refine hasSparseHalf_of_ordered G S hScard ?_
        have hcpos : 0 < c * (c - 1) := Nat.mul_pos (by omega) (by omega)
        have hord_c : 4 * (2 * (Vxr.card * Vyg.card + Vxg.card * Vyr.card)) ≤ c ^ 2 + (Vx.card + Vy.card) ^ 2 := by
          dsimp only [c]; zify at hdiff1 hdiff2 ⊢
          have hd : (0 : ℤ) ≤ ((Vx.card + Vy.card : ℤ) - ((Vxr.card + Vyg.card : ℤ) - (Vxg.card + Vyr.card))) *
              ((Vx.card + Vy.card : ℤ) + ((Vxr.card + Vyg.card : ℤ) - (Vxg.card + Vyr.card))) :=
            mul_nonneg (by linarith) (by linarith)
          linarith [sq_nonneg ((Vxr.card : ℤ) - Vyg.card), sq_nonneg ((Vxg.card : ℤ) - Vyr.card), hd]
        have hstep1 : c * (c - 1) * (4 * ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card) ≤
            m * (m - 1) * (c ^ 2 + (Vx.card + Vy.card) ^ 2) := by
          calc c * (c - 1) * (4 * ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card)
              = 4 * (c * (c - 1) * ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card) := by ring
            _ ≤ 4 * (m * (m - 1) * (2 * (Vxr.card * Vyg.card + Vxg.card * Vyr.card))) := Nat.mul_le_mul_left 4 hSord
            _ = m * (m - 1) * (4 * (2 * (Vxr.card * Vyg.card + Vxg.card * Vyr.card))) := by ring
            _ ≤ m * (m - 1) * (c ^ 2 + (Vx.card + Vy.card) ^ 2) := Nat.mul_le_mul_left _ hord_c
        have hstep2 : m * (m - 1) * c ^ 2 ≤ c * (c - 1) * m ^ 2 := by
          zify [show 1 ≤ c by omega]
          by_cases hm0 : m = 0
          · rw [hm0]; simp
          · zify [show 1 ≤ m by omega]
            have h1 : (0 : ℤ) ≤ (m : ℤ) * (c : ℤ) * ((c : ℤ) - m) :=
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sub_nonneg.mpr (by exact_mod_cast hmc))
            linarith
        have hstep3 : m * (m - 1) * (Vx.card + Vy.card) ^ 2 ≤ c * (c - 1) * (Vx.card + Vy.card) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hmc (Nat.sub_le_sub_right hmc 1))
        have h4ord : 4 * ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤ m ^ 2 + (Vx.card + Vy.card) ^ 2 :=
          Nat.le_of_mul_le_mul_left (by
            have h12 : c * (c - 1) * (4 * ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card) ≤
                c * (c - 1) * m ^ 2 + c * (c - 1) * (Vx.card + Vy.card) ^ 2 := by
              calc c * (c - 1) * (4 * ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card)
                  ≤ m * (m - 1) * (c ^ 2 + (Vx.card + Vy.card) ^ 2) := hstep1
                _ = m * (m - 1) * c ^ 2 + m * (m - 1) * (Vx.card + Vy.card) ^ 2 := by ring
                _ ≤ c * (c - 1) * m ^ 2 + c * (c - 1) * (Vx.card + Vy.card) ^ 2 := Nat.add_le_add hstep2 hstep3
            linarith) hcpos
        have hc1_imp := hcheck1 m (Vx.card + Vy.card) (by omega) (by omega)
        have hres : 25 * ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤ n ^ 2 := by omega
        exact hres
    · push Not at hmc
      obtain ⟨S, hScard, bx, by_, hbxby, hSord⟩ := hcomp.2 hmc
      refine hasSparseHalf_of_ordered G S hScard ?_
      have h4ord : 4 * ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤ (2 * m - c) ^ 2 + (Vx.card + Vy.card) ^ 2 := by
        have h8 : 8 * ((Vxr.card + by_) * (Vyg.card + bx) + (Vxg.card + by_) * (Vyr.card + bx)) ≤
            (2 * m - c) ^ 2 + (Vx.card + Vy.card) ^ 2 := by
          have h2m : 2 * m - c = c + 2 * (bx + by_) := by omega
          rw [h2m]; dsimp only [c]; zify at hdiff1 hdiff2 ⊢
          have hd : (0 : ℤ) ≤ ((Vx.card + Vy.card : ℤ) - ((Vxr.card + Vyg.card : ℤ) - (Vxg.card + Vyr.card))) *
              ((Vx.card + Vy.card : ℤ) + ((Vxr.card + Vyg.card : ℤ) - (Vxg.card + Vyr.card))) :=
            mul_nonneg (by linarith) (by linarith)
          linarith [sq_nonneg ((Vxr.card : ℤ) + by_ - Vyg.card - bx), sq_nonneg ((Vxg.card : ℤ) + by_ - Vyr.card - bx), hd]
        omega
      have hc2_imp := hcheck2 (2 * m - c) (Vx.card + Vy.card) (by omega) (by omega)
      have hres : 25 * ((S ×ˢ S).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤ n ^ 2 := by omega
      exact hres

lemma vega_case3_Prop45 {n i : ℕ} (hi : 2 ≤ i) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {dY dR : Bool} {f : Fin n → VegaVertex i} (hV : VegaBlowup G dY dR f)
    (hdeg_yr : n < 3 * ((vSet f 0).card + (vSet f 4).card + (vSet f 5).card + (vSet f 10).card))
    (hdeg_yb : n < 3 * ((vSet f 1).card + (vSet f 3).card + (vSet f 5).card + (vSet f 10).card))
    (hdeg_yg : n < 3 * ((vSet f 2).card + (vSet f 3).card + (vSet f 4).card + (vSet f 10).card))
    (hdeg_xr : n < 3 * ((vSet f 0).card + (vSet f 7).card + (vSet f 8).card + (vSet f 9).card))
    (hdeg_xb : n < 3 * ((vSet f 1).card + (vSet f 6).card + (vSet f 8).card + (vSet f 9).card))
    (hdeg_xg : n < 3 * ((vSet f 2).card + (vSet f 6).card + (vSet f 7).card + (vSet f 9).card))
    (B_num A_num A_den : ℕ) (hAden : 0 < A_den)
    (hVRB : 10000 * (vSet f 0).card ≤ B_num * n)
    (hVBB : 10000 * (vSet f 1).card ≤ B_num * n)
    (hVGB : 10000 * (vSet f 2).card ≤ B_num * n)
    (hand : ∀ W ⊆ vSet f 0 ∪ vSet f 1 ∪ vSet f 2, ∀ m, W.card = 2 * m →
      ∃ Q ⊆ W, Q.card = m ∧ A_den * ((Q ×ˢ Q).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤ A_num * m ^ 2)
    (halg : ∀ m M : ℕ, 60000 * M + 60000 * m ≤ (6 * B_num + 10000) * n → 2 * m ≤ n →
      25 * (A_num * m ^ 2 + 2 * A_den * m * M) ≤ A_den * n ^ 2) :
    HasSparseHalf G := by
  let VR := vSet f 0; let VB := vSet f 1; let VG := vSet f 2
  let Vxr := vSet f 3; let Vxb := vSet f 4; let Vxg := vSet f 5
  let Vyr := vSet f 6; let Vyb := vSet f 7; let Vyg := vSet f 8
  let Vx := vSet f 9; let Vy := vSet f 10
  let VΓ := VR ∪ VB ∪ VG
  let NX := Vxr ∪ Vxb ∪ Vxg ∪ Vy
  let NY := Vyr ∪ Vyb ∪ Vyg ∪ Vx
  have hpart : VR.card + VB.card + VG.card + Vxr.card + Vxb.card + Vxg.card +
      Vyr.card + Vyb.card + Vyg.card + Vx.card + Vy.card = n := vSet_part f
  have hVΓ_card : VΓ.card = VR.card + VB.card + VG.card := vSet_card_VΓ f
  have hNX_card : NX.card = Vxr.card + Vxb.card + Vxg.card + Vy.card := vSet_card_NX f
  have hNY_card : NY.card = Vyr.card + Vyb.card + Vyg.card + Vx.card := vSet_card_NY f
  have hVΓ_b : ∀ u ∈ VΓ, isBorder (f u) := by
    intro u hu
    simp only [VΓ, VR, VB, VG, Finset.mem_union, mem_vSet] at hu
    cases hfu : f u with
    | red _ | blue _ | green _ => simp [isBorder]
    | cycleX c => cases c <;> (simp only [vCls, hfu] at hu; omega)
    | cycleY c => cases c <;> (simp only [vCls, hfu] at hu; omega)
    | apexX | apexY => simp only [vCls, hfu] at hu; omega
  have hdisj_NX : Disjoint NX VΓ := by
    simp only [NX, VΓ, Finset.disjoint_union_right, Finset.disjoint_union_left]
    exact ⟨⟨⟨⟨⟨vSet_disjoint f (by decide), vSet_disjoint f (by decide)⟩, vSet_disjoint f (by decide)⟩, vSet_disjoint f (by decide)⟩,
            ⟨⟨⟨vSet_disjoint f (by decide), vSet_disjoint f (by decide)⟩, vSet_disjoint f (by decide)⟩, vSet_disjoint f (by decide)⟩⟩,
            ⟨⟨⟨vSet_disjoint f (by decide), vSet_disjoint f (by decide)⟩, vSet_disjoint f (by decide)⟩, vSet_disjoint f (by decide)⟩⟩
  have hdisj_NY : Disjoint NY VΓ := by
    simp only [NY, VΓ, Finset.disjoint_union_right, Finset.disjoint_union_left]
    exact ⟨⟨⟨⟨⟨vSet_disjoint f (by decide), vSet_disjoint f (by decide)⟩, vSet_disjoint f (by decide)⟩, vSet_disjoint f (by decide)⟩,
            ⟨⟨⟨vSet_disjoint f (by decide), vSet_disjoint f (by decide)⟩, vSet_disjoint f (by decide)⟩, vSet_disjoint f (by decide)⟩⟩,
            ⟨⟨⟨vSet_disjoint f (by decide), vSet_disjoint f (by decide)⟩, vSet_disjoint f (by decide)⟩, vSet_disjoint f (by decide)⟩⟩
  by_cases hside : NY.card ≤ NX.card
  · let M := max (max Vxr.card Vxb.card) Vxg.card
    refine prop45_side hi hV NX VΓ M hdisj_NX hVΓ_b ?_ (by omega) ?_ ?_
    · intro u hu v hv hadj
      have hfv := (hV.2.2 u v).mp hadj
      simp only [NX, Vxr, Vxb, Vxg, Vy, Finset.mem_union, mem_vSet] at hu hv
      cases hfu : f u with
      | cycleX c =>
        cases hfv' : f v with
        | cycleX c' => simp [VegaAdj, VegaForward, hfu, hfv'] at hfv
        | apexY => simp [VegaAdj, VegaForward, hfu, hfv'] at hfv
        | cycleY c' => cases c' <;> (simp only [vCls, hfv'] at hv; omega)
        | _ => simp only [vCls, hfv'] at hv; omega
      | apexY =>
        cases hfv' : f v with
        | cycleX c' => simp [VegaAdj, VegaForward, hfu, hfv'] at hfv
        | apexY => simp [VegaAdj, VegaForward, hfu, hfv'] at hfv
        | cycleY c' => cases c' <;> (simp only [vCls, hfv'] at hv; omega)
        | _ => simp only [vCls, hfv'] at hv; omega
      | cycleY c => cases c <;> (simp only [vCls, hfu] at hu; omega)
      | _ => simp only [vCls, hfu] at hu; omega
    · intro u hu
      have hsub : NX.filter (fun s => G.Adj u s) ⊆ match f u with | .red _ => Vxr | .blue _ => Vxb | .green _ => Vxg | _ => ∅ := by
        intro s hs; rw [Finset.mem_filter] at hs
        have hfv := (hV.2.2 u s).mp hs.2
        have hsu := hs.1
        simp only [NX, Vxr, Vxb, Vxg, Vy, Finset.mem_union, mem_vSet] at hsu
        cases hfu : f u with
        | red _ => cases hfs : f s with
          | cycleX c => rw [hfu, hfs] at hfv; cases c <;> simp [VegaAdj, VegaForward] at hfv; simp [Vxr, mem_vSet, vCls, hfs]
          | cycleY c => cases c <;> (simp only [vCls, hfs] at hsu; omega)
          | apexX | apexY => rw [hfu, hfs] at hfv; simp [VegaAdj, VegaForward] at hfv
          | _ => simp [vCls, hfs] at hsu
        | blue _ => cases hfs : f s with
          | cycleX c => rw [hfu, hfs] at hfv; cases c <;> simp [VegaAdj, VegaForward] at hfv; simp [Vxb, mem_vSet, vCls, hfs]
          | cycleY c => cases c <;> (simp only [vCls, hfs] at hsu; omega)
          | apexX | apexY => rw [hfu, hfs] at hfv; simp [VegaAdj, VegaForward] at hfv
          | _ => simp [vCls, hfs] at hsu
        | green _ => cases hfs : f s with
          | cycleX c => rw [hfu, hfs] at hfv; cases c <;> simp [VegaAdj, VegaForward] at hfv; simp [Vxg, mem_vSet, vCls, hfs]
          | cycleY c => cases c <;> (simp only [vCls, hfs] at hsu; omega)
          | apexX | apexY => rw [hfu, hfs] at hfv; simp [VegaAdj, VegaForward] at hfv
          | _ => simp [vCls, hfs] at hsu
        | cycleX _ | cycleY _ | apexX | apexY => have := hVΓ_b u hu; simp [isBorder, hfu] at this
      have hle := Finset.card_le_card hsub
      cases hfu : f u with
      | red _ => simp only [hfu] at hle; exact le_trans hle (le_trans (le_max_left _ _) (le_max_left _ _))
      | blue _ => simp only [hfu] at hle; exact le_trans hle (le_trans (le_max_right _ _) (le_max_left _ _))
      | green _ => simp only [hfu] at hle; exact le_trans hle (le_max_right _ _)
      | cycleX _ | cycleY _ | apexX | apexY => simp only [hfu, Finset.card_empty, Nat.le_zero] at hle; rw [hle]; exact Nat.zero_le _
    · intro W hWV hWcard
      let m := n / 2 - NX.card
      obtain ⟨Q, hQW, hQcard, hQord⟩ := hand W hWV m hWcard
      refine ⟨Q, hQW, hQcard, ?_⟩
      by_cases hm0 : m = 0
      · have hQ0 : Q = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hQ0; dsimp only [m] at hm0; rw [hm0]; simp
      have hNX_lt : NX.card < n / 2 := by omega
      have hM_le : 60000 * M + 60000 * m ≤ (6 * B_num + 10000) * n := by
        dsimp only [VR, VB, VG, Vxr, Vxb, Vxg, Vyr, Vyb, Vyg, Vx, Vy] at *
        have h1 : 3 * (vSet f 3).card < 3 * (vSet f 0).card + 3 * NX.card - n := by omega
        have h2 : 3 * (vSet f 4).card < 3 * (vSet f 1).card + 3 * NX.card - n := by omega
        have h3 : 3 * (vSet f 5).card < 3 * (vSet f 2).card + 3 * NX.card - n := by omega
        have hBn : (6 * B_num + 10000) * n = 6 * (B_num * n) + 10000 * n := by ring
        have hM1 : 60000 * (vSet f 3).card + 60000 * m ≤ (6 * B_num + 10000) * n := by rw [hBn]; omega
        have hM2 : 60000 * (vSet f 4).card + 60000 * m ≤ (6 * B_num + 10000) * n := by rw [hBn]; omega
        have hM3 : 60000 * (vSet f 5).card + 60000 * m ≤ (6 * B_num + 10000) * n := by rw [hBn]; omega
        dsimp [M, Vxr, Vxb, Vxg]; omega
      have hbound := halg m M hM_le (by omega)
      have hmul : A_den * (25 * (((Q ×ˢ Q).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card + 2 * m * M)) ≤ A_den * n ^ 2 := by
        calc A_den * (25 * (((Q ×ˢ Q).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card + 2 * m * M))
            = 25 * (A_den * ((Q ×ˢ Q).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card + 2 * A_den * m * M) := by ring
          _ ≤ 25 * (A_num * m ^ 2 + 2 * A_den * m * M) := Nat.mul_le_mul_left 25 (Nat.add_le_add_right hQord _)
          _ ≤ A_den * n ^ 2 := hbound
      exact Nat.le_of_mul_le_mul_left hmul hAden
  · let M := max (max Vyr.card Vyb.card) Vyg.card
    refine prop45_side hi hV NY VΓ M hdisj_NY hVΓ_b ?_ (by omega) ?_ ?_
    · intro u hu v hv hadj
      have hfv := (hV.2.2 u v).mp hadj
      simp only [NY, Vyr, Vyb, Vyg, Vx, Finset.mem_union, mem_vSet] at hu hv
      cases hfu : f u with
      | cycleY c =>
        cases hfv' : f v with
        | cycleY c' => simp [VegaAdj, VegaForward, hfu, hfv'] at hfv
        | apexX => simp [VegaAdj, VegaForward, hfu, hfv'] at hfv
        | cycleX c' => cases c' <;> (simp only [vCls, hfv'] at hv; omega)
        | _ => simp only [vCls, hfv'] at hv; omega
      | apexX =>
        cases hfv' : f v with
        | cycleY c' => simp [VegaAdj, VegaForward, hfu, hfv'] at hfv
        | apexX => simp [VegaAdj, VegaForward, hfu, hfv'] at hfv
        | cycleX c' => cases c' <;> (simp only [vCls, hfv'] at hv; omega)
        | _ => simp only [vCls, hfv'] at hv; omega
      | cycleX c => cases c <;> (simp only [vCls, hfu] at hu; omega)
      | _ => simp only [vCls, hfu] at hu; omega
    · intro u hu
      have hsub : NY.filter (fun s => G.Adj u s) ⊆ match f u with | .red _ => Vyr | .blue _ => Vyb | .green _ => Vyg | _ => ∅ := by
        intro s hs; rw [Finset.mem_filter] at hs
        have hfv := (hV.2.2 u s).mp hs.2
        have hsu := hs.1
        simp only [NY, Vyr, Vyb, Vyg, Vx, Finset.mem_union, mem_vSet] at hsu
        cases hfu : f u with
        | red _ => cases hfs : f s with
          | cycleY c => rw [hfu, hfs] at hfv; cases c <;> simp [VegaAdj, VegaForward] at hfv; simp [Vyr, mem_vSet, vCls, hfs]
          | cycleX c => cases c <;> (simp only [vCls, hfs] at hsu; omega)
          | apexX | apexY => rw [hfu, hfs] at hfv; simp [VegaAdj, VegaForward] at hfv
          | _ => simp [vCls, hfs] at hsu
        | blue _ => cases hfs : f s with
          | cycleY c => rw [hfu, hfs] at hfv; cases c <;> simp [VegaAdj, VegaForward] at hfv; simp [Vyb, mem_vSet, vCls, hfs]
          | cycleX c => cases c <;> (simp only [vCls, hfs] at hsu; omega)
          | apexX | apexY => rw [hfu, hfs] at hfv; simp [VegaAdj, VegaForward] at hfv
          | _ => simp [vCls, hfs] at hsu
        | green _ => cases hfs : f s with
          | cycleY c => rw [hfu, hfs] at hfv; cases c <;> simp [VegaAdj, VegaForward] at hfv; simp [Vyg, mem_vSet, vCls, hfs]
          | cycleX c => cases c <;> (simp only [vCls, hfs] at hsu; omega)
          | apexX | apexY => rw [hfu, hfs] at hfv; simp [VegaAdj, VegaForward] at hfv
          | _ => simp [vCls, hfs] at hsu
        | cycleX _ | cycleY _ | apexX | apexY => have := hVΓ_b u hu; simp [isBorder, hfu] at this
      have hle := Finset.card_le_card hsub
      cases hfu : f u with
      | red _ => simp only [hfu] at hle; exact le_trans hle (le_trans (le_max_left _ _) (le_max_left _ _))
      | blue _ => simp only [hfu] at hle; exact le_trans hle (le_trans (le_max_right _ _) (le_max_left _ _))
      | green _ => simp only [hfu] at hle; exact le_trans hle (le_max_right _ _)
      | cycleX _ | cycleY _ | apexX | apexY => simp only [hfu, Finset.card_empty, Nat.le_zero] at hle; rw [hle]; exact Nat.zero_le _
    · intro W hWV hWcard
      let m := n / 2 - NY.card
      obtain ⟨Q, hQW, hQcard, hQord⟩ := hand W hWV m hWcard
      refine ⟨Q, hQW, hQcard, ?_⟩
      by_cases hm0 : m = 0
      · have hQ0 : Q = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hQ0; dsimp only [m] at hm0; rw [hm0]; simp
      have hNY_lt : NY.card < n / 2 := by omega
      have hM_le : 60000 * M + 60000 * m ≤ (6 * B_num + 10000) * n := by
        dsimp only [VR, VB, VG, Vxr, Vxb, Vxg, Vyr, Vyb, Vyg, Vx, Vy] at *
        have h1 : 3 * (vSet f 6).card < 3 * (vSet f 0).card + 3 * NY.card - n := by omega
        have h2 : 3 * (vSet f 7).card < 3 * (vSet f 1).card + 3 * NY.card - n := by omega
        have h3 : 3 * (vSet f 8).card < 3 * (vSet f 2).card + 3 * NY.card - n := by omega
        have hBn : (6 * B_num + 10000) * n = 6 * (B_num * n) + 10000 * n := by ring
        have hM1 : 60000 * (vSet f 6).card + 60000 * m ≤ (6 * B_num + 10000) * n := by rw [hBn]; omega
        have hM2 : 60000 * (vSet f 7).card + 60000 * m ≤ (6 * B_num + 10000) * n := by rw [hBn]; omega
        have hM3 : 60000 * (vSet f 8).card + 60000 * m ≤ (6 * B_num + 10000) * n := by rw [hBn]; omega
        dsimp [M, Vyr, Vyb, Vyg]; omega
      have hbound := halg m M hM_le (by omega)
      have hmul : A_den * (25 * (((Q ×ˢ Q).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card + 2 * m * M)) ≤ A_den * n ^ 2 := by
        calc A_den * (25 * (((Q ×ˢ Q).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card + 2 * m * M))
            = 25 * (A_den * ((Q ×ˢ Q).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card + 2 * A_den * m * M) := by ring
          _ ≤ 25 * (A_num * m ^ 2 + 2 * A_den * m * M) := Nat.mul_le_mul_left 25 (Nat.add_le_add_right hQord _)
          _ ≤ A_den * n ^ 2 := hbound
      exact Nat.le_of_mul_le_mul_left hmul hAden

theorem wishpool_solution : wishpool_target_prop := by
  intro n G i hi dY dR f hV hdeg hi3
  classical
  have hpart := vSet_part f
  obtain ⟨hdeg_xr, hdeg_xb, hdeg_xg, hdeg_yr, hdeg_yb, hdeg_yg, hdeg_ax, hdeg_bi⟩ := vega_deg_single hi hV hdeg
  obtain ⟨hdeg_b0_g0, hdeg_ri_g0⟩ := vega_deg_pairs hi hV hdeg
  obtain ⟨hvr_lb, hvg_lb⟩ := vega_prop43 hi hV hdeg
  have hvb_gt_vg : (vSet f 2).card < (vSet f 1).card := by linarith only [hpart, hdeg_bi, hdeg_xb, hdeg_yb]
  have hvxb_gt_vxg : (vSet f 5).card < (vSet f 4).card := by linarith only [hpart, hdeg_bi, hdeg_xb, hdeg_yg]
  have hvyb_gt_vyg : (vSet f 8).card < (vSet f 7).card := by linarith only [hpart, hdeg_bi, hdeg_yb, hdeg_xg]
  have h42i : 3 * ((vSet f 0).card + (vSet f 1).card + (vSet f 2).card) < n + 3 * ((vSet f 9).card + (vSet f 10).card) := by
    linarith only [hpart, hdeg_xr, hdeg_xb, hdeg_xg, hdeg_ax]
  have hxy15 : 15 * ((vSet f 9).card + (vSet f 10).card) < n := by
    have h2 : 2 * ((vSet f 9).card + (vSet f 10).card + 1) ≤ (i - 1) * ((vSet f 9).card + (vSet f 10).card + 1) :=
      Nat.mul_le_mul_right _ (by clear * - hi3; omega)
    linarith only [h2, hvr_lb, hvg_lb, hvb_gt_vg, h42i]
  by_cases hVR_big : n ≤ 10 * (vSet f 0).card
  · exact vega_case1_VR hV hVR_big hvxb_gt_vxg hvyb_gt_vyg hxy15 hdeg_xr hdeg_yr
      (by linarith only [hpart, hdeg_xr, hdeg_xb, hdeg_xg, hdeg_ax, hdeg_b0_g0])
  · push Not at hVR_big
    have hdiff1 : (vSet f 3).card + (vSet f 8).card ≤ (vSet f 5).card + (vSet f 6).card + ((vSet f 9).card + (vSet f 10).card) := by
      linarith only [hpart, hdeg_xb, hdeg_xg, hdeg_yr, hdeg_yb]
    have hdiff2 : (vSet f 5).card + (vSet f 6).card ≤ (vSet f 3).card + (vSet f 8).card + ((vSet f 9).card + (vSet f 10).card) := by
      linarith only [hpart, hdeg_xr, hdeg_xb, hdeg_yb, hdeg_yg]
    have hborder_sub : ∀ (W : Finset (Fin n)), W ⊆ vSet f 0 ∪ vSet f 1 ∪ vSet f 2 → ∀ u ∈ W, isBorder (f u) := by
      intro W hWV u hu
      have hmem := hWV hu
      simp only [Finset.mem_union, mem_vSet] at hmem
      cases hfu : f u with
      | red _ | blue _ | green _ => simp [isBorder]
      | cycleX c => cases c <;> (simp only [vCls, hfu] at hmem; rcases hmem with (h | h) | h <;> exact absurd h (by decide))
      | cycleY c => cases c <;> (simp only [vCls, hfu] at hmem; rcases hmem with (h | h) | h <;> exact absurd h (by decide))
      | apexX | apexY => simp only [vCls, hfu] at hmem; rcases hmem with (h | h) | h <;> exact absurd h (by decide)
    by_cases hi4 : 4 ≤ i
    · have hxy30 : 30 * ((vSet f 9).card + (vSet f 10).card) < n := by
        have h3 : 3 * ((vSet f 9).card + (vSet f 10).card + 1) ≤ (i - 1) * ((vSet f 9).card + (vSet f 10).card + 1) :=
          Nat.mul_le_mul_right _ (by clear * - hi4; omega)
        linarith only [h3, hvr_lb, hVR_big]
      by_cases hVB_big : 1020 * n ≤ 10000 * (vSet f 1).card
      · exact vega_case2_VB hV hdeg_xb hdeg_yb
          (by linarith only [hpart, hdeg_xr, hdeg_xb, hdeg_xg, hdeg_ax, hdeg_ri_g0])
          hdiff1 hdiff2 (1020 * n) 30 hxy30 hVB_big
          (fun a b ha hb => by
            have ha' : 10000 * a ≤ 3980 * n := by clear * - ha; omega
            have ha2 := Nat.pow_le_pow_left ha' 2
            have hb2 := Nat.pow_le_pow_left hb 2
            ring_nf at ha2 hb2; clear * - ha2 hb2; omega)
          (fun a b ha hb => by
            have ha' : 30 * a ≤ 11 * n := by clear * - ha hb; omega
            have ha2 := Nat.pow_le_pow_left ha' 2
            have hb2 := Nat.pow_le_pow_left hb 2
            ring_nf at ha2 hb2; clear * - ha2 hb2; omega)
      · push Not at hVB_big
        exact vega_case3_Prop45 hi hV hdeg_yr hdeg_yb hdeg_yg hdeg_xr hdeg_xb hdeg_xg
          1020 3 16 (by decide) (by linarith only [hVR_big]) (by linarith only [hVB_big]) (by linarith only [hvb_gt_vg, hVB_big])
          (fun W hWV m hWcard => andrasfai_sparse_ge4 hi hV W m hWcard (hborder_sub W hWV))
          (fun m M hM hm => by
            have h1 : 60000 * M + 60000 * m ≤ 16120 * n := by clear * - hM; omega
            have h1m := Nat.mul_le_mul_left m h1
            have hsq : (0 : ℤ) ≤ (43500 * (m : ℤ) - 6448 * n) ^ 2 := sq_nonneg _
            have hnsq : (0 : ℤ) ≤ (n : ℤ) ^ 2 := sq_nonneg _
            zify at h1m ⊢
            linarith only [h1m, hsq, hnsq])
    · have hi_eq3 : i = 3 := by clear * - hi3 hi4; omega
      subst hi_eq3
      have hxy20 : 20 * ((vSet f 9).card + (vSet f 10).card) < n := by linarith only [hvr_lb, hVR_big]
      by_cases hVB_big : 1032 * n ≤ 10000 * (vSet f 1).card
      · exact vega_case2_VB hV hdeg_xb hdeg_yb
          (by linarith only [hpart, hdeg_xr, hdeg_xb, hdeg_xg, hdeg_ax, hdeg_ri_g0])
          hdiff1 hdiff2 (1032 * n) 20 hxy20 hVB_big
          (fun a b ha hb => by
            have ha' : 10000 * a ≤ 3968 * n := by clear * - ha; omega
            have ha2 := Nat.pow_le_pow_left ha' 2
            have hb2 := Nat.pow_le_pow_left hb 2
            ring_nf at ha2 hb2; clear * - ha2 hb2; omega)
          (fun a b ha hb => by
            have ha' : 60 * a ≤ 23 * n := by clear * - ha hb; omega
            have ha2 := Nat.pow_le_pow_left ha' 2
            have hb2 := Nat.pow_le_pow_left hb 2
            ring_nf at ha2 hb2; clear * - ha2 hb2; omega)
      · push Not at hVB_big
        exact vega_case3_Prop45 hi hV hdeg_yr hdeg_yb hdeg_yg hdeg_xr hdeg_xb hdeg_xg
          1032 178 1000 (by decide) (by linarith only [hVR_big]) (by linarith only [hVB_big]) (by linarith only [hvb_gt_vg, hVB_big])
          (fun W hWV m hWcard => andrasfai_sparse_i3 hV W m hWcard (hborder_sub W hWV))
          (fun m M hM hm => by
            have h1 : 60000 * M + 60000 * m ≤ 16192 * n := by clear * - hM; omega
            have h1m := Nat.mul_le_mul_left m h1
            have hsq : (0 : ℤ) ≤ (27330 * (m : ℤ) - 4048 * n) ^ 2 := sq_nonneg _
            have hnsq : (0 : ℤ) ≤ (n : ℤ) ^ 2 := sq_nonneg _
            zify at h1m ⊢
            linarith only [h1m, hsq, hnsq])
