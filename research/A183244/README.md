# A183244의 모든 고정 행

Lean 4.33.1과 mathlib v4.33.1을 사용한다. 주정리는 [A183244.lean](A183244.lean)의 `A183244.fixed_row`이다. `entry (s+1) n`은 원소가 각각 원래 자리에서 적어도 `n`칸 움직이는, 크기 `2*n+s`인 순열의 개수다. OEIS는 행과 열을 모두 1부터 센다.

행을 $s+1$로 쓰면, 모든 자연수 $s$와 $n\ge s$에 대해

$$
T(s+1,n) =
\sum_{k=0}^s k!(s-k)!\,G_{s,k}^2\,[(k+1)(s-k+1)]^{n-s}.
$$

여기서 $G_{s,k}$는 $s+2$개의 라벨이 붙은 꼭짓점을 가진 교대 트리 중 자기 이웃보다 큰 꼭짓점이 정확히 $k+1$개인 것의 수다. [트리의 Lean 정의](A183244/OrderedTrees.lean)는 mathlib의 `SimpleGraph.IsTree`를 사용한다. 수열과 삼각형의 원래 정의는 [OEIS A183244](https://oeis.org/A183244)와 [OEIS A029847](https://oeis.org/A029847)에서 확인할 수 있다.

초기 열 $n<s$에도 하나의 유한합이 있다. $N=2n+s$, $I=\{0,\ldots,N-1\}$라 두면

$$
T(s+1,n)=\sum_{S\subseteq I}(-1)^{|S|}
\prod_{i\in I}\#\{j\in I\setminus S:\ |j-i|\ge n\}.
$$

각 곱은 $S$에 속한 열을 비워 둔 채 각 행이 갈 곳을 독립적으로 고르는 방법의 수다. 포함배제를 적용하면 모든 열을 한 번씩 쓰는 배치만 남는다. 이 식 자체는 모든 열에 성립한다. 두 식을 합친 정리가 `A183244.all_columns`이다.

예를 들어 6행은 $t\ge0$일 때 $T(6,5+t)=240\cdot6^t+798768\cdot10^t+20402016\cdot12^t$이다. 따라서 5열과 6열은 각각 21,201,024와 252,813,312이며 [OEIS 표](https://oeis.org/A183244)와 일치한다.

## 실행

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean)은 일반식, 모든 열에 대한 식, 그리고 1·6·7·8행 정리의 공리 의존성을 출력한다. [검증 출력](Axioms.txt)에서 각 정리의 결과를 확인할 수 있다.

## 증명의 구성

1. [순열판의 성장](A183244/Board/Growth.lean). 기존 A183245–A183247 증명의 행·열 삽입 전단사를 재사용한다. 두 모서리의 점유 수가 $(k,l)$인 순열은 판이 커질 때 $(k+1)(l+1)$배가 된다. 이 버전은 $s=0$도 포함한다.
2. [초기 순열판의 분해](A183244/BaseSplit.lean). $n=s$일 때 양 끝과 가운데를 세 블록으로 분할한다. 가운데로 들어오고 나가는 두 단사함수를 고정하면, 남은 자리의 전단사가 $k!(s-k)!$개다. [반사 대칭](A183244/ArmSymm.lean)이 두 단사함수의 개수를 같게 만든다.
3. [단사함수의 수](A183244/WordRanks.lean). 가운데의 각 위치가 어느 끝으로 가는지 이진 단어로 기록한다. 단어를 고정하고 가능한 자리를 차례대로 세면 개수는 유한한 곱이다.
4. [교대 트리와의 대응](A183244/FerrersTrees.lean). 같은 단어가 지정하는 Ferrers 그래프의 생성나무 개수가 그 곱과 일치한다. [라벨이 붙은 트리의 분해](A183244/OrderedTrees.lean)를 통해 이 합이 바로 $G_{s,k}$임을 증명한다.
5. [초기 열의 포함배제](A183244/PrefixClosed.lean). 임의의 0–1 행렬에 대해 Ryser의 퍼머넌트 공식을 증명하고 이를 이 순열판에 적용한다. 초기 열을 재귀 계산하는 [행 전개식](A183244/Board/PermBase.lean)도 제공한다. [6·7·8행의 계수](A183244/RowExamples.lean)는 Lean 커널로 계산한다.

## Ferrers 그래프 정리의 출처

Ferrers 그래프의 생성나무 곱 공식은 Ehrenborg와 van Willigenburg의 [정리 2.1](https://www.ms.uky.edu/~jrge/papers/Ferrers_graphs.pdf#page=3)이다. 교대 트리의 정의와 열 인덱스는 Postnikov의 [Intransitive Trees](https://math.mit.edu/~apost/papers/intran_journal.pdf)를 따른다.

[A183244/Dependencies/FerrersBound](A183244/Dependencies/FerrersBound)와 [FerrersEquality.lean](A183244/FerrersEquality.lean)은 Ho Boon Suan의 [FerrersBound 리비전 49bdf47](https://github.com/boonsuan/FerrersBound/tree/49bdf47cc096f37a4abe3eebf09a327a590fba81)에서 등호 방향에 필요한 소스를 가져와 Lean 4.33.1로 이식했다. 원본의 MIT 라이선스와 저작권 고지는 [LICENSE-FerrersBound](LICENSE-FerrersBound)에 있다.
