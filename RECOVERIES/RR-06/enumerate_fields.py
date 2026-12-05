from itertools import product

count = feasible = 0
for view in product(range(2), repeat=3):
    for outcomes in product(range(4), repeat=3):
        for image in range(4):
            fields = set()
            for source in range(8):
                projection = answer = 0
                for m in range(3):
                    if source >> m & 1:
                        projection |= 1 << view[m]
                        answer |= outcomes[m]
                if projection == image:
                    fields.add(answer)
            for target in range(4):
                safe = [m for m in range(3) if image >> view[m] & 1 and not outcomes[m] & ~target]
                covered = answered = 0
                for m in safe:
                    covered |= 1 << view[m]
                    answered |= outcomes[m]
                assert (target in fields) == (covered == image and answered == target)
                count += 1
            if fields:
                possible = forced = 0
                for m in range(3):
                    if image >> view[m] & 1:
                        possible |= outcomes[m]
                for a in range(2):
                    if any(image >> v & 1 and all(outcomes[m] >> a & 1 for m in range(3) if view[m] == v) for v in range(2)):
                        forced |= 1 << a
                assert (len(fields) == 1) == (possible == forced)
                feasible += 1
print(count, "candidate tests;", feasible, "feasible fixed-image uniqueness tests")
