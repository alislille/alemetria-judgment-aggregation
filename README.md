# Alemetria: Judgment Aggregation and Structural Stability

Author: Alisa Vladimirovna Blinkova. This repository concerns a theoretical sociological problem: when can information about local distributions of individual judgments justify a conclusion about the stability of a collective judgment under changes of its logically equivalent presentation?

## Abstract (EN)

In the conception of sociological measurement developed by [Yu. N. Tolstova (2018, pp. 39–40)](https://socis.isras.ru/files/File/2018/2018_12/Tolstova.pdf#page=1), mathematical modelling is regarded as a means of relating theoretical and empirical knowledge. In examining this conception, [N. S. Babich (2026, pp. 189–190)](https://www.soc4m.ru/index.php/soc4m/article/download/SCPQYW/9523#page=9) characterizes measurement as modelling observation. Developing this methodological perspective, the author distinguishes measurement accuracy from the sufficiency of available data to justify a research conclusion. Even when individual responses are recorded without error, the transition to aggregate distributions may obscure information about combinations of judgments held by individual participants.

This problem is investigated through judgment aggregation theory ([C. List and P. Pettit, 2002](https://doi.org/10.1017/S0266267102001098)). A solution is established for one mathematical formulation of the open question posed by [M. Miyashita (2026, § 5.3)](https://doi.org/10.1007/s00355-026-01659-5), concerning the dependence of collective judgments on aggregation procedures when both a proposition and its negation occur.

Let $W$ be a finite set of possible complete individual judgment combinations, and let $F\subsetneq W$ be the nonempty set of combinations satisfying the conclusion under consideration. Let $A$ and $D$ denote monotone direct and dual collective event-scoring maps into a bounded linearly ordered scale. Conjunction and disjunction are evaluated by minimum and maximum, respectively.

The exact lower and upper bounds on collective evaluations are proved to be

$$L(F)=\max_{w\in F}\min\{A(\{w\}),D(\{w\})\},$$

$$U(F)=\min_{w\notin F}\max\{A(W\setminus\{w\}),D(W\setminus\{w\})\}.$$

The exact set of attained evaluations under logically equivalent procedures permitting redundant subexpressions is

$$[L(F),U(F)]\cap(\operatorname{im}A\cup\operatorname{im}D),$$

where $\operatorname{im}A$ and $\operatorname{im}D$ are the sets of direct and dual event scores. In the direct-only regime, $D=A$; in the direct-and-dual regime both maps are permitted. Under unrestricted logical negation, the dual score is defined by

$$D(E)=N(A(W\setminus E)),$$

where $E$ is the event being evaluated and $N$ is an order-reversing involution, meaning that applying it twice restores the original value.

In the model permitting arbitrary negation, a necessary and sufficient condition for the stability of collective judgments is established. With classical binary individual judgments, an odd number of participants and a strict majority rule, the outcome for a logically nontrivial conclusion remains invariant under all admissible procedures if and only if more than half of the participants share the same complete judgment set. Otherwise, both opposing outcomes are attainable.

When the common odd group size can vary, the spectrum of combinatorial trade volumes is proved to coincide with the spectrum of residual volumes of differences between groups with identical joint response distributions through a specified order but differing stability of collective judgments. Residual volume counts the records remaining on each side after cancellation of identical complete judgment sets with multiplicities.

Applying the previously published result on gaps in the volume spectrum of combinatorial trades with repeated blocks ([A. V. Blinkova, 2026, Section 3, Theorem 1](https://doi.org/10.5281/zenodo.25166650)) establishes restrictions on small volumes of such differences. These results determine formal limits on the justification of inferences about the stability of collective judgments when information about the structure of individual responses is incomplete.

This research was conducted within the independent Alemetria research project. The author formulated the research problem, determined the scientific direction and developed the sociological interpretation of the results. Generative AI assisted with mathematical proof development, formalization and machine verification in Lean.

## Аннотация (RU)

В концепции социологического измерения [Ю. Н. Толстовой (2018, с. 39–40)](https://socis.isras.ru/files/File/2018/2018_12/Tolstova.pdf#page=1) математическое моделирование рассматривается как средство соотнесения теоретического и эмпирического знания. Анализируя данную концепцию, [Н. С. Бабич (2026, с. 189–190)](https://www.soc4m.ru/index.php/soc4m/article/download/SCPQYW/9523#page=9) характеризует измерение как моделирующее наблюдение. Развивая эту методологическую позицию, автор разграничивает корректность измерения и достаточность полученных данных для обоснования исследовательского вывода. Даже при безошибочной регистрации индивидуальных ответов переход к сводным распределениям может сопровождаться утратой информации о сочетаниях суждений отдельных участников.

Данная проблема исследуется средствами теории агрегирования суждений ([К. Лист и Ф. Петтит, 2002](https://doi.org/10.1017/S0266267102001098)). Получено решение одной из математических постановок открытого вопроса [М. Мияситы (2026, § 5.3)](https://doi.org/10.1007/s00355-026-01659-5), касающегося зависимости коллективного суждения от процедуры агрегирования при одновременном вхождении высказывания и его отрицания.

Пусть $W$ обозначает конечное множество возможных полных сочетаний индивидуальных суждений, а $F\subsetneq W$ — непустое множество сочетаний, при которых исследуемое заключение истинно. Через $A$ и $D$ обозначим монотонные функции прямой и двойственной коллективной оценки событий на ограниченной линейно упорядоченной шкале. При вычислении конъюнкции используется минимум оценок, дизъюнкции — максимум.

Доказано, что точные нижняя и верхняя границы коллективной оценки определяются выражениями:

$$L(F)=\max_{w\in F}\min\{A(\{w\}),D(\{w\})\},$$

$$U(F)=\min_{w\notin F}\max\{A(W\setminus\{w\}),D(W\setminus\{w\})\}.$$

Множество всех достижимых оценок при логически эквивалентных процедурах, допускающих избыточные логические выражения, имеет вид:

$$[L(F),U(F)]\cap(\operatorname{im}A\cup\operatorname{im}D),$$

где $\operatorname{im}A$ и $\operatorname{im}D$ — множества значений прямых и двойственных оценок событий. В режиме прямого голосования полагается $D=A$; при прямом и двойственном голосовании используются обе функции. При произвольном логическом отрицании двойственная оценка определяется как

$$D(E)=N(A(W\setminus E)),$$

где $E$ — оцениваемое событие, а $N$ — преобразование, меняющее порядок значений и возвращающее исходное значение при двукратном применении.

В модели с произвольным отрицанием установлено необходимое и достаточное условие устойчивости коллективного суждения. При классических двоичных индивидуальных суждениях, нечётном числе участников и правиле строгого большинства итог по логически нетривиальному заключению сохраняется при всех допустимых процедурах тогда и только тогда, когда более половины участников имеют одинаковый полный набор суждений. В противном случае достижимы оба противоположных итога.

Доказано также совпадение спектров объёмов комбинаторных обменов и объёмов различий между группами с одинаковыми совместными распределениями ответов до заданного порядка, но различной устойчивостью коллективного суждения, при возможности выбора общей нечётной численности групп. Объём различия определяется числом записей, остающихся в каждой группе после исключения совпадающих полных наборов ответов с учётом их частот.

Применение ранее опубликованного результата о пробелах в спектре объёмов комбинаторных обменов с повторяющимися блоками ([А. В. Блинкова, 2026, разд. 3, теорема 1](https://doi.org/10.5281/zenodo.25166650)) позволило установить ограничения на малые объёмы таких различий. Тем самым определены формальные границы обоснованности выводов об устойчивости коллективных суждений при неполной информации о структуре индивидуальных ответов.

Исследование выполнено в рамках самостоятельного научного проекта «Алеметрия». Автор сформулировала исследовательскую проблему, определила научное направление и разработала социологическую интерпретацию результатов. Генеративный ИИ использовался при разработке математических доказательств, их формализации и машинной проверке в Lean.

## Mathematical scope
The work develops an explicitly defined event-semantics extension of Masaki Miyashita's study of agenda dependence. In particular, his [2026 article, §5.3](https://doi.org/10.1007/s00355-026-01659-5) leaves extensions permitting mixed polarities for further investigation. Our model evaluates arbitrary Boolean events on a bounded linearly ordered scale and permits semantically equivalent protocol trees. It distinguishes direct votes from the negation of the vote on a complementary event, with a monotone aggregation map and (for the full regime) an order-reversing involution. For a nontrivial conclusion event (both it and its complement are nonempty), attainment of the extremal judgments uses complete normal forms; the exact set of attained evaluations assumes redundant subexpressions are admissible. It does **not** assert equivalence with the original syntactic agenda class or solve every interpretation of §5.3.

For classical individual judgments and strict majority among an odd number of voters, stability of a nontrivial conclusion in this class is equivalent to one complete individual judgment pattern having a strict majority. Otherwise both outcomes are attained. Two profiles with identical local marginal distributions of order at most t can nevertheless differ in stability. For t ≥ 1 and V > 0, the formalization gives an exact correspondence between existence of a t-exchange of residual volume V in dimension m and existence of a corresponding stability change for some common odd electorate size, not for each predetermined electorate size. By applying the previously proved theorem on volume gaps for trades with repeated blocks directly, if V < 2^(t+1), the necessary form is V = 2^(t+1) − 2^j with 0 ≤ j ≤ t. The reverse correspondence is proved for every existing nonzero exchange. A further theorem realizing every admissible numerical value from the Gaps attainability theorem has not been included. A finite constructed illustration is not empirical evidence.

## Scientific background
- M. Miyashita, *Agenda manipulation under doctrinal paradox*, Social Choice and Welfare 67, 799–820 (2026), §5.3. [DOI](https://doi.org/10.1007/s00355-026-01659-5).
- N. S. Babich, *Проблематика социологического измерения в теоретическом наследии Ю. Н. Толстовой*, Социология:4М 35(2), 181–200 (2026), especially pp. 189–190. [DOI](https://doi.org/10.19181/4m.2026.35.2.6). Babich's reconstruction of Tolstova's understanding of sociological measurement as model-based observation motivates the question of what information the chosen representation retains. This is methodological background, not attribution of the mathematical results or endorsement.
- A. V. Blinkova, *О гипотезе о пробелах в спектре объёмов комбинаторных обменов с повторяющимися блоками*, [DOI](https://doi.org/10.5281/zenodo.25166650). The theorem on volume gaps for trades with repeated blocks is an explicit mathematical dependency; its 30-module transitive source import closure is pinned and recorded in GAPS_UPSTREAM.md. The upstream license and notice are retained separately.

- D. S. Krotov, *On the gaps of the spectrum of volumes of trades*, Journal of Combinatorial Designs 26(3), 119–126 (2018), [DOI](https://doi.org/10.1002/jcd.21592), [author’s preprint](https://arxiv.org/abs/1811.00015); and E. Ghorbani, S. Kamali, G. B. Khosrovshahi, D. S. Krotov, *On the Volumes and Affine Types of Trades*, Electronic Journal of Combinatorics 27(1), P1.29 (2020), § 1, p. 2, [DOI](https://doi.org/10.37236/8367). These works establish the historical mathematical background on simple trades; the latter records the repeated-block case as open at the time. Repetitions matter here because multiple individuals can have the same complete response pattern. The immediate mathematical dependency for that case is the published theorem on volume gaps for trades with repeated blocks (A. V. Blinkova, 2026).

- Yu. N. Tolstova, *Соотнесение теоретического и эмпирического знания при использовании математических методов в социологическом исследовании*, Социологические исследования, no. 12, 39–48 (2018), [DOI](https://doi.org/10.31857/S013216250003164-3). Theoretical and empirical knowledge and the role of mathematical modelling in sociological measurement.
- C. List and P. Pettit, *Aggregating Sets of Judgments: An Impossibility Result*, Economics & Philosophy 18(1), 89–110 (2002), [DOI](https://doi.org/10.1017/S0266267102001098). Foundational formulation of judgment aggregation over logically interrelated propositions.

## Selected Challenge targets
The 13 selected declarations are listed in comparator.json. The solution retains all 61 original CP01 public theorems plus the unconditional Gaps composition. Auxiliary theorems, conditional results and the constructed example are not independent claims of novelty. The exact original agenda constraints, fixed-agenda interpolation variant, and global numeric attainment over all allowed V remain outside this candidate's demonstrated scope.

## Author contribution and AI assistance

Within her independent research project Alemetria, Alisa Vladimirovna Blinkova formulated the research problem, defined the scientific question and directed the investigation, including its sociological interpretation. Generative AI assisted with mathematical proof development, formalization and verification in Lean.

## Environment
Lean 4.35.0; Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679. See lake-manifest.json for all dependency pins. After restoring dependencies, lake build is the intended entry point. Comparator accepts only the standard axioms propext, Classical.choice and Quot.sound. All 41 project source files were rebuilt by Lake with nine pinned cached external dependencies on 24 December 2026 (exit 0). A fresh Lean kernel replay and an audit of 62 named declarations each returned exit 0. The independent automated reviewer compared the 13 selected target types and separately reproduced the own proof modules. The preceding pinned candidate dfb994bf06af5bf59f91b983d31377a62ea41b6e passed external Palomar mechanical verification on 24 December 2026; its automated editorial review found no blocking problems, requesting the clarification of the exact range given above. This documentation revision changes no Lean proof or Comparator target. This revision has not yet been submitted to or registered by Palomar. No human peer review or historical priority is claimed.
